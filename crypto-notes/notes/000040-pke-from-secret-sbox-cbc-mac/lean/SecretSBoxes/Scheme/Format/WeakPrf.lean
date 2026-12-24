import SecretSBoxes.Scheme.Format.Coins
import SecretSBoxes.Scheme.Format.Layers
import Shared.Complexity.Bits.Renaming

/-!
# A key with any distribution will do

The key of a generalized weak PRF (Definition 6.10) is uniform, while our tables are not. So the uniform key serves as a
one-time pad for them. An evaluation point consists of the padded tables and an input, and the function removes the pad.
-/

noncomputable section
namespace SecretSBoxes.Scheme
open Complexity Cryptography Bridges

variable {K C Ω : Type} [AddCommGroup K] [Bits K] [LinearBits K] [Finite K]
  [AddCommGroup C] [Bits C] [LinearBits C] [Finite C] [Finite Ω] [Nonempty Ω] {M L l π s d : ℕ} {ε : ℝ}

/-- A key under a one-time pad is uniform, and independent of whatever was drawn with it. -/
theorem law_padded_key {X : Type} (pad : Str l ≃ K) (key : Ω → K) (view : Ω → X) :
    (law fun q : Ω × Str l => (key q.1 + pad q.2, view q.1)) = (unif K).prod (law view) := by
  rw [← law_id, ← law_pair, law_prod, law_prod']
  exact Law.bind_congr _ fun ω =>
    law_comp (law_bijective (pad.trans (Equiv.addLeft (key ω))).bijective) fun h => (h, view ω)

/-- Values that look uniform given the inputs still do so given the padded key. -/
theorem padded_key_hides (pad : Str l ≃ K) (key : Ω → K) {x : Ω → Fin M → C} {y : Ω → Str M}
    (h : PseudorandomGiven (law fun ω => (x ω, y ω)) s ε) :
    (law fun q : Ω × Str l => (key q.1 + pad q.2, x q.1, y q.1)) ≈[s, ε]
      law fun q : (Ω × Str l) × Str M => (key q.1.1 + pad q.1.2, x q.1.1, q.2) := by
  have fresh : (law fun ω => (x ω, y ω)) ≈[s, ε] law fun q : Ω × Str M => (x q.1, q.2) := by
    rw [law_pair x fun y : Str M => y, law_id]
    exact h
  rw [law_padded_key pad key fun ω => (x ω, y ω), law_right_comm]
  exact law_padded_key pad (fun q : Ω × Str M => key q.1) (fun q => (x q.1, q.2)) ▸ fresh.prod_right (unif K)

/-- The function of a key and an evaluation point, which are given as one string. -/
def unpadded (f : K × C → F2) (pad : Str l → K) (point : Str π → K × C) (x : Str (l + π)) : F2 :=
  f (point (fun i => x (i.natAdd l)) + (pad fun i => x (i.castAdd π), 0))

theorem unpadded_append (f : K × C → F2) (pad : Str l → K) (point : Str π ≃ K × C) (k : Str l) (key : K) (x : C) :
    unpadded f pad point (Fin.append k (point.symm (key + pad k, x))) = f (key, x) := by
  simp [unpadded, LinearBits.add_add_cancel_right]

theorem HasFormula.unpadded {f : K × C → F2} (h : HasFormula f s d) {pad : Str l → K} {point : Str π → K × C}
    (hpad : IsProj pad) (hpoint : IsProj point) : HasFormula (unpadded f pad point) (s * 2) d :=
  h.comp two_pos (e := 0) (fun j => by
    simp only [LinearBits.bit_add]
    exact (proj (.bit j (hpoint.comp (by fun_prop)))).add
      (proj (.bit j ((hpad.comp (by fun_prop)).prodMk (.const _))))) |>.mono le_rfl (zero_add d).le

/-- Each output bit of a shift depends on at most one input bit. -/
theorem one_local {H : Str l → Str π} (h : IsShift H) (i : Fin π) :
    ∃ (p : ℕ) (g : F2 → F2), ∀ k, H k i = g (ThreeXors.nth k p) := by
  obtain ⟨_, ⟨⟨p, _⟩, rfl⟩ | ⟨b, rfl⟩, c, e⟩ := h ⟨i, ()⟩
  · have read (k : Fin l → Fin 2) : ThreeXors.nth k p = k p := dite_eq_left p.2
    exact ⟨p, (· + c), fun k => (e k).trans (congrArg (fun b : F2 => b + c) (read k).symm)⟩
  · exact ⟨0, fun _ => b + c, e⟩

/-- A small formula whose values look uniform, given its inputs, is a shallow generalized weak PRF. -/
theorem HasFormula.shallowWeakPrf {n w : ℕ} {f : K × C → F2} (formula : HasFormula f s d)
    (μ : Law (K × (Fin (2 ^ (4 * n + 3)) → C)))
    (secure : PseudorandomGiven (μ.map fun ω => (ω.2, fun a => f (ω.1, ω.2 a))) (2 ^ L) (1 / 2 ^ (L + 2)))
    (short : len K + len C ≤ 2 ^ w) (size : 4 * s ≤ 2 ^ w) : Generic.ShallowWeakPrf n w d L := by
  let M := 2 ^ (4 * n + 3)
  obtain ⟨r, draw, -, close⟩ := exists_coins μ (L + 2)
  have rounded : PseudorandomGiven (law fun ρ => ((draw ρ).2, fun a => f ((draw ρ).1, (draw ρ).2 a))) (2 ^ L) (1 / 2 ^ L) :=
    ((close.map _).indist.trans secure).pseudorandomGiven.mono le_rfl (by rw [half_add_half, half_add_half])
  obtain ⟨key, hkey⟩ := exists_isRenaming K
  obtain ⟨point, hpoint⟩ := exists_isRenaming (K × C)
  let g := Scheme.unpadded f key.symm point.symm
  have shallow : HasFormula g (s * 2) d := formula.unpadded hkey.proj_symm hpoint.proj_symm
  let H (ρ : Fin (r + 1)) (k : Str (len K)) (a : Fin M) := point ((draw ρ).1 + key.symm k, (draw ρ).2 a)
  have value (ρ k a) : g (ThreeXors.append k (H ρ k a)) = f ((draw ρ).1, (draw ρ).2 a) :=
    (congrArg g (append_eq ..)).trans (unpadded_append f key.symm point.symm ..)
  refine ⟨len K, len (K × C), g, by omega, by rwa [len_prod], shallow.exists_level (by omega),
    shallow.hasProgram (by omega), r, H, fun ρ a => ?_, ?_⟩
  · exact one_local (H := (H ρ · a))
      (hpoint.proj.isShift.comp ((hkey.proj_symm.isShift.const_add _).prodMk (.const _)))
  have written : IsProj fun v : K × (Fin M → C) × Str M =>
      Sum.elim (fun q : Fin M × Fin (len (K × C)) => point (v.1, v.2.1 q.1) q.2) v.2.2 :=
    .sumElim (.pi fun q => (IsProj.apply q.2).comp (hpoint.proj.comp (by fun_prop))) (by fun_prop)
  have hidden := (padded_key_hides key.symm (fun ρ => (draw ρ).1) rounded).map_proj written
  have coins := (describes_finRange (r + 1)).pairs_unif (describes_bits (len K))
  refine ind_of_indist coins (coins.pairs_unif (describes_bits M)) ?_
  refine (congrArg₂ (Indist _ _) (law_congr fun q => ?_) rfl).mp hidden
  exact congrArg (Sum.elim _) (funext fun a => (value q.1 q.2 a).symm)

end SecretSBoxes.Scheme
