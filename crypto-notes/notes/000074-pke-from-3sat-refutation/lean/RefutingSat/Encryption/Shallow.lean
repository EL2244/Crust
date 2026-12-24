import RefutingSat.Encryption.Chain
import RefutingSat.Translation.Coins
import RefutingSat.Translation.Layers
import Shared.Complexity.Bits.Renaming

/-!
# The condition (Shallow)

The key of a generalized weak PRF is uniform, while the key of our generator is drawn together with its juntas. So the
uniform key serves as a one-time pad for the other. An evaluation point consists of the padded key and the juntas of one
output. The function removes the pad, looks up the bits that the juntas read, and adds their values.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Bridges Finset

variable {T K : Type} [Fintype T] [Fintype K] [DecidableEq K] {l h B N L : ℕ}

/-- A padded key and, for each junta, unit vectors for the positions that it reads, and its truth table. -/
abbrev EvaluationPoint (T K : Type) (l : ℕ) : Type := Str l × (T → (K → Str l) × ((K → F2) → F2))

def Junta.describe (j : Junta K (Fin l)) : (K → Str l) × ((K → F2) → F2) := (fun i => Pi.single (j.reads i) 1, j.table)

/-- The weak PRF, as a function of a key and an evaluation point. -/
def weakPrf (x : Str l × EvaluationPoint T K l) : F2 :=
  ∑ t, ∑ w, (x.2.2 t).2 w * ∏ i, (∑ p, (x.2.2 t).1 i p * (x.2.1 p + x.1 p) + w i + 1)

theorem weakPrf_describe (pad key : Str l) (F : T → Junta K (Fin l)) :
    weakPrf (pad, key + pad, fun t => (F t).describe) = ∑ t, (F t).eval key := by
  have cancel (p) : (key + pad) p + pad p = key p := add_add_cancel_right (key p) (pad p)
  have lookup (q : Fin l) : ∑ p, (Pi.single q 1 : Str l) p * key p = key q := single_one_dotProduct q key
  refine sum_congr rfl fun t _ => ?_
  simp only [Junta.describe, cancel, lookup, fun w => F2.prod_add_add_one (fun i => key ((F t).reads i)) w]
  simp [Junta.eval]

theorem hasFormula_weakPrf (reads : Fintype.card K ≤ 2 ^ h) :
    HasFormula (weakPrf (T := T) (K := K) (l := l))
      (Fintype.card T * (2 ^ Fintype.card K * (1 + 2 ^ h * (l * 3 + 3)) + 1) + 1) (1 + h + 1) := by
  refine (HasFormula.sum univ fun t _ => .sum univ fun w _ => .mul (.proj ?_)
    (.prod (d := 1) h univ reads (Nat.succ_pos _) fun i _ => .add (.add
      (.sum univ fun p _ => .mul (d := 0) (.proj ?_) (.add (.proj ?_) (.proj ?_)))
      (.proj (.const _))) (.proj (.const _)))).mono (by simp) le_rfl
  all_goals fun_prop

/-- Each output bit of a shift depends on at most one input bit. -/
theorem one_local {π : ℕ} {H : Str l → Str π} (h : IsShift H) (i : Fin π) :
    ∃ (p : ℕ) (g : F2 → F2), ∀ k, H k i = g (ThreeXors.nth k p) := by
  obtain ⟨_, ⟨⟨p, _⟩, rfl⟩ | ⟨b, rfl⟩, c, e⟩ := h ⟨i, ()⟩
  · have read (k : Fin l → Fin 2) : ThreeXors.nth k p = k p := dite_eq_left p.2
    exact ⟨p, (· + c), fun k => (e k).trans (congrArg (fun b : F2 => b + c) (read k).symm)⟩
  · exact ⟨0, fun _ => b + c, e⟩

/-- A key under a one-time pad is uniform, and independent of whatever was drawn with it. -/
theorem law_padded_key {Ω X : Type} [Finite Ω] [Nonempty Ω] (key : Ω → Str l) (view : Ω → X) :
    (law fun q : Ω × Str l => (key q.1 + q.2, view q.1)) = (unif (Str l)).prod (law view) := by
  rw [← law_id, ← law_pair, law_prod, law_prod']
  exact Law.bind_congr _ fun ω => law_comp (law_add_left (key ω)) fun h => (h, view ω)

/-- **Lemma 8.8,** second half. A cipher whose decryption is a short sum of juntas gives a shallow weak PRF. -/
theorem JuntaCipher.shallowWeakPrf {n w D : ℕ} (cipher : JuntaCipher T K (Fin l) (2 ^ (4 * n + 3)) N 4)
    (reads : Fintype.card K ≤ 2 ^ h) (few_terms : Fintype.card T ≤ B) (few_reads : 2 ^ 2 ^ h ≤ B) (short_key : l ≤ B)
    (eight : 8 ≤ B) (wide : B ^ 6 ≤ 2 ^ w) (deep : h + 2 ≤ D) (few_juntas : juntaCount (Fintype.card K) l ≤ N)
    (level : 2 ^ L ≤ N) : Generic.ShallowWeakPrf n w D L := by
  let M := 2 ^ (4 * n + 3)
  let π := len (EvaluationPoint T K l)
  obtain ⟨γ, ideal, generator⟩ := cipher.exists_generator (Fin M) (Fintype.card_fin M).le
  obtain ⟨r, draw, -, close⟩ := exists_coins γ (budget N 4)
  obtain ⟨write, wiring⟩ := exists_isRenaming (EvaluationPoint T K l)
  let split (x : Str (l + π)) := (fun i : Fin l => x (i.castAdd π), write.symm fun i : Fin π => x (i.natAdd l))
  let H (ρ : Fin (r + 1)) (k : Str l) (a : Fin M) := write ((draw ρ).2 + k, fun t => ((draw ρ).1 a t).describe)
  have tables : 2 ^ Fintype.card K ≤ B := (Nat.pow_le_pow_right two_pos reads).trans few_reads
  have factors : 2 ^ h ≤ B := Nat.lt_two_pow_self.le.trans few_reads
  have size : 2 * (B * (B * (1 + B * (B * 3 + 3)) + 1) + 1) ≤ 2 ^ w := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le eight
    exact le_trans (by ring_nf; omega) wide
  have splits : IsProj split := .prodMk (by fun_prop) (wiring.proj_symm.comp (by fun_prop))
  have formula : HasFormula (fun x => weakPrf (split x)) (B * (B * (1 + B * (B * 3 + 3)) + 1) + 1) D :=
    ((hasFormula_weakPrf reads).comp (e := 0) one_pos fun j => .proj (splits.bit j)).mono
      (by rw [mul_one]; gcongr) (by omega)
  have short : l + π ≤ 2 ^ w :=
    calc l + π = l + (l + Fintype.card T * (Fintype.card K * l + 2 ^ Fintype.card K)) := by simp [π, len_prod, len_fun]
      _ ≤ B + (B + B * (B * B + B)) := by have := reads.trans factors; gcongr
      _ ≤ _ := le_trans (by ring_nf; omega) size
  refine ⟨l, π, fun x => weakPrf (split x), by omega, by omega, formula.exists_level size,
    formula.hasProgram size, r, H,
    fun ρ a => one_local (H := (H ρ · a)) (wiring.proj.isShift.comp ((IsShift.id.const_add _).prodMk (.const _))), ?_⟩
  -- The values look uniform given the juntas, also after rounding, and given the padded key.
  let view (c : (Fin M → T → Junta K (Fin l)) × Str l) := (c.1, values c.1 c.2)
  have rounded : Alike N 3 (law fun ρ => view (draw ρ)) (ideal.prod (unif _)) :=
    Alike.trans ((close.map view).mono (one_div_le_one_div_of_le (budget_pos N 4)
      (by exact_mod_cast Nat.lt_two_pow_self.le))).indist generator
  have padded : Alike N 2 (law fun q : _ × Str l => ((draw q.1).2 + q.2, view (draw q.1)))
      (law fun q : (_ × Str l) × Str M => ((draw q.1.1).2 + q.1.2, (draw q.1.1).1, q.2)) := by
    refine (Alike.of_steps (n := 2) (by omega) (((Indist.prod_map_fst rounded).prod_right (unif (Str l))).mono le_rfl
      (by push_cast; linarith))).congr (law_padded_key (fun ρ => (draw ρ).2) fun ρ => view (draw ρ)) ?_
    rw [law_right_comm, law_map, ← law_id (Ω := Str M), ← law_pair]
    exact law_padded_key (fun q : _ × Str M => (draw q.1).2) fun q => ((draw q.1).1, q.2)
  have describe : Bitwise N 1 fun (v : Str l × (Fin M → T → Junta K (Fin l)) × Str M) a t => (v.2.1 a t).describe :=
    .pi fun a => .pi fun t => ((Easy.junta (by fun_prop) (by simpa using few_juntas)).map Junta.describe).bitwise
  have whole := (Bitwise.proj IsProj.id.fst).pair (describe.pair (Bitwise.proj IsProj.id.snd.snd))
  have described := padded.map whole
  have written := Indist.map_proj described
    (f := fun v => Sum.elim (fun q : Fin M × Fin π => write (v.1, v.2.1 q.1) q.2) v.2.2)
    (.sumElim (.pi fun q => (IsProj.apply q.2).comp (wiring.proj.comp (by fun_prop))) (by fun_prop))
  have small : 2 ^ L ≤ budget N 1 := le_budget (by omega)
  have coins := (describes_finRange (r + 1)).pairs_unif (describes_bits l)
  refine ind_of_indist coins (coins.pairs_unif (describes_bits M)) ?_
  simp only [law_map] at written
  refine (congrArg₂ (Indist _ _) (law_congr fun q => congrArg (Sum.elim _) (funext fun a => ?_)) rfl).mp
    (written.mono small (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast small)))
  refine (weakPrf_describe q.2 _ _).symm.trans (congrArg weakPrf ?_)
  refine Eq.trans ?_ (congrArg split (append_eq q.2 (H q.1 q.2 a)).symm)
  exact Prod.ext (funext fun i => (Fin.append_left q.2 (H q.1 q.2 a) i).symm)
    (write.eq_symm_apply.2 (funext fun i => (Fin.append_right q.2 (H q.1 q.2 a) i).symm))

end RefutingSat
