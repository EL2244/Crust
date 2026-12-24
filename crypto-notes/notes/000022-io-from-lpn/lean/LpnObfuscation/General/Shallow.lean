import LpnObfuscation.Cipher.Formulas
import LpnObfuscation.General.Layers
import Shared.Complexity.Bits.Renaming

/-! # A shallow cipher is a generalized weak PRF

The key of a generalized weak PRF is uniform, while the key of our cipher is drawn together with the ciphertexts. So the
uniform key serves as a one-time pad for the other. An evaluation point consists of the padded key and one ciphertext,
and the function removes the pad and decrypts. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Bridges

variable {G : GateSet} {K C Ω : Type} [AddCommGroup K] [Bits K] [LinearBits K] [Finite K]
  [AddCommGroup C] [Bits C] [LinearBits C] [Finite C] [Finite Ω] [Nonempty Ω] {M L l π s d : ℕ}

/-- A key under a one-time pad is uniform, and independent of whatever was drawn with it. -/
theorem law_padded_key {X : Type} (pad : Str l ≃ K) (key : Ω → K) (view : Ω → X) :
    (law fun q : Ω × Str l => (key q.1 + pad q.2, view q.1)) = (unif K).prod (law view) := by
  rw [← law_id, ← law_pair, law_prod, law_prod']
  exact Law.bind_congr _ fun ω =>
    law_comp (law_bijective (pad.trans (Equiv.addLeft (key ω))).bijective) fun h => (h, view ω)

/-- The decryptions look uniform to an observer who sees the ciphertexts and the padded key. -/
theorem padded_key_hides (pad : Str l ≃ K) (key : Ω → K) {c : Ω → Fin M → C} {m : Ω → Str M}
    (h : LooksUniform G (L + 1) (law fun ω => (c ω, m ω))) :
    (law fun q : Ω × Str l => (key q.1 + pad q.2, c q.1, m q.1)) ≈[G; 2 ^ L, 1 / 2 ^ L]
      law fun q : (Ω × Str l) × Str M => (key q.1.1 + pad q.1.2, c q.1.1, q.2) := by
  rw [LooksUniform, ← unif_prod_unif] at h
  have fresh : (law fun ω => (c ω, m ω)) ≈[G; 2 ^ L, 1 / 2 ^ L] law fun q : Ω × Str M => (c q.1, q.2) := by
    rw [law_pair c fun y : Str M => y, law_id]
    exact h.prod_map_fst.mono (Nat.pow_le_pow_right two_pos L.le_succ) (le_of_eq (by ring))
  rw [law_padded_key pad key fun ω => (c ω, m ω), law_right_comm]
  exact law_padded_key pad (fun q : Ω × Str M => key q.1) (fun q => (c q.1, q.2)) ▸ fresh.prod_right (unif K)

/-- The function of a key and an evaluation point, which are given as one string. -/
def unpadAndDecrypt (decrypt : K × C → F2) (pad : Str l → K) (point : Str π → K × C) (x : Str (l + π)) : F2 :=
  decrypt (point (fun i => x (i.natAdd l)) + (pad fun i => x (i.castAdd π), 0))

theorem unpadAndDecrypt_append (decrypt : K × C → F2) (pad : Str l → K) (point : Str π ≃ K × C) (k : Str l) (key : K)
    (c : C) : unpadAndDecrypt decrypt pad point (Fin.append k (point.symm (key + pad k, c))) = decrypt (key, c) := by
  have cancel : key + pad k + pad k = key := Faithful.inj (funext fun i => by
    simp only [bits, LinearBits.bit_add, add_assoc, CharTwo.add_self_eq_zero, add_zero])
  simp [unpadAndDecrypt, cancel]

theorem HasFormula.unpadAndDecrypt {decrypt : K × C → F2} (h : HasFormula decrypt s d) {pad : Str l → K}
    {point : Str π → K × C} (hpad : IsProj pad) (hpoint : IsProj point) :
    HasFormula (unpadAndDecrypt decrypt pad point) (s * 2) d :=
  h.comp two_pos fun j => by
    simp only [LinearBits.bit_add]
    exact (of_proj (.bit j (hpoint.comp (by fun_prop)))).add
      (of_proj (.bit j ((hpad.comp (by fun_prop)).prodMk (.const _))))

/-- Each output bit of a shift depends on at most one input bit. -/
theorem one_local {H : Str l → Str π} (h : IsShift H) (i : Fin π) :
    ∃ (p : ℕ) (g : F2 → F2), ∀ k, H k i = g (ThreeXors.nth k p) := by
  obtain ⟨_, ⟨⟨p, _⟩, rfl⟩ | ⟨b, rfl⟩, c, e⟩ := h ⟨i, ()⟩
  · have read (k : Fin l → Fin 2) : ThreeXors.nth k p = k p := dite_eq_left p.2
    exact ⟨p, (· + c), fun k => (e k).trans (congrArg (fun b : F2 => b + c) (read k).symm)⟩
  · exact ⟨0, fun _ => b + c, e⟩

theorem HasShallowCipher.weakPrf {n w : ℕ} (h : HasShallowCipher G (2 ^ (4 * n + 3)) s d (L + 2)) (size : 4 * s ≤ 2 ^ w) :
    Quoted.ShallowWeakPrf G n w d L := by
  let M := 2 ^ (4 * n + 3)
  obtain ⟨K, C, _, _, _, _, _, _, _, _, decrypt, joint, short, formula, secure⟩ := h
  obtain ⟨r, draw, -, secure⟩ := secure.exists_coins
  obtain ⟨eK, hK⟩ := exists_isRenaming K
  obtain ⟨eP, hP⟩ := exists_isRenaming (K × C)
  let f := unpadAndDecrypt decrypt eK.symm eP.symm
  have shallow : HasFormula f (s * 2) d := formula.unpadAndDecrypt hK.proj_symm hP.proj_symm
  let H (ρ : Fin (r + 1)) (k : Str (len K)) (a : Fin M) := eP ((draw ρ).1 + eK.symm k, (draw ρ).2 a)
  have decrypts (ρ k a) : f (ThreeXors.append k (H ρ k a)) = decrypt ((draw ρ).1, (draw ρ).2 a) :=
    (congrArg f (append_eq ..)).trans (unpadAndDecrypt_append decrypt eK.symm eP.symm ..)
  refine ⟨len K, len (K × C), f, by omega, by rw [len_prod]; omega, shallow.exists_level (by omega),
    shallow.hasProgram (by omega), r, H, fun ρ a => ?_, ?_⟩
  · exact one_local (H := (H ρ · a)) (hP.proj.isShift.comp ((hK.proj_symm.isShift.const_add _).prodMk (.const _)))
  have written : IsProj fun v : K × (Fin M → C) × Str M =>
      Sum.elim (fun q : Fin M × Fin (len (K × C)) => eP (v.1, v.2.1 q.1) q.2) v.2.2 :=
    .sumElim (.pi fun q => (IsProj.apply q.2).comp (hP.proj.comp (by fun_prop))) (by fun_prop)
  have hidden := (padded_key_hides eK.symm (fun ρ => (draw ρ).1) secure).map_proj written
  have coins := (describes_finRange (r + 1)).pairs_unif (describes_bits (len K))
  refine (Quoted.ind_iff coins (coins.pairs_unif (describes_bits M)) _ _ _).2 ?_
  rw [Quoted.inv_eq]
  refine (congrArg₂ (IndistWith G _ _) (law_congr fun q => ?_) rfl).mp hidden
  exact congrArg (Sum.elim _) (funext fun a => (decrypts q.1 q.2 a).symm)

end LpnObfuscation
