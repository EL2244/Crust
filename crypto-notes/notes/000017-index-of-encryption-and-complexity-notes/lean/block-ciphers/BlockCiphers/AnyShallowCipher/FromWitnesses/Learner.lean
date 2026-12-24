import BlockCiphers.AnyShallowCipher.FromWitnesses.OccamsRazor

/-! The choice of the parameters for learning from witnesses. -/

noncomputable section
namespace BlockCiphers.AnyShallowCipher
open ThreeXors ThreeXors.Bridge ThreeXors.Split ThreeXors.Nat' Filter Pke Pke.Keys Pke.Natural Classical

theorem HasLearner.mono {v p E s t : ℕ} {φ : KeyedFormula v p} (h : HasLearner φ E s) (le : s ≤ t) : HasLearner φ E t :=
  let ⟨A, ⟨k, hk, c⟩, e⟩ := h; ⟨A, ⟨k, hk.trans le, c⟩, e⟩
theorem pow_le_two_pow_log (n e : ℕ) : n ^ e ≤ 2 ^ (e * (n.log2 + 1)) := by
  rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_log2_self (n := n)).le _

theorem learner_of_verifier {v p c : ℕ} (hv : 12 ≤ v) (hp : p ≤ v ^ c) (φ : KeyedFormula v p) (deep : φ.depth ≤ c * v.log2) :
    ∃ ψ : Formula (Fin (v ^ (3 * c + 4)) ⊕ Fin v), ψ.depth ≤ (3 * c + 4) * v.log2 ∧ ∀ k,
      HasCirc (fun (y : V (v ^ (3 * c + 4))) (_ : Unit) => (if ∃ x : ThreeXors.Bits (Fin v), ψ.val (Sum.elim y x) = 1 then 1 else 0 : F2)) (2 ^ k) →
      HasLearner φ (v ^ c) (2 ^ (k + (c + 1) * (v.log2 + 1) + 2)) := by
  have L3 : 3 ≤ v.log2 := (Nat.le_log2 (by omega)).2 (by omega)
  have E0 : 0 < v ^ c := Nat.pow_pos (by omega)
  have sq : v ^ (c + 2) = v ^ c * (v * v) := by ring
  obtain ⟨ι⟩ : Nonempty (Ix (v ^ (c + 2)) p v ↪ Fin (v ^ (3 * c + 4))) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    have e : v ^ (3 * c + 4) = v ^ c * (v ^ (c + 2) * v ^ c * (v * v)) := by ring
    have a : v ^ (c + 2) * (p + 1) ≤ v ^ (c + 2) * v ^ c * 2 := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    have b : v ≤ v ^ (c + 2) * v ^ c := (Nat.le_self_pow (by omega) v).trans (Nat.le_mul_of_pos_right _ E0)
    have d := Nat.mul_le_mul_left (v ^ (c + 2) * v ^ c) (show 4 ≤ v * v by nlinarith)
    have := Nat.le_mul_of_pos_left (v ^ (c + 2) * v ^ c * (v * v)) E0
    omega)
  obtain ⟨ψ, d, ok⟩ := verifier φ ι (pow_le_two_pow_log v (c + 2)) ((Nat.le_self_pow (by omega) v).trans (pow_le_two_pow_log v (c + 2)))
  refine ⟨ψ, d.trans (by nlinarith [Nat.zero_le (c * v.log2)]), fun k circ => ?_⟩
  obtain ⟨Sr, cS, hS⟩ := search φ ι.injective ((IsProj.apply ()).comp_circ circ) fun y => if_congr (exists_congr fun x => ok y x) rfl rfl
  have size : v * (2 ^ k + 1) + 2 ^ φ.depth ≤ 2 ^ (k + (c + 1) * (v.log2 + 1) + 2) := by
    have a : v * (2 ^ k + 1) ≤ 2 ^ ((c + 1) * (v.log2 + 1)) * (2 ^ k * 2) := Nat.mul_le_mul
      ((Nat.le_self_pow (by omega) v).trans (pow_le_two_pow_log v (c + 1))) (by have := Nat.two_pow_pos k; omega)
    have b : 2 ^ φ.depth ≤ 2 ^ (k + (c + 1) * (v.log2 + 1)) := Nat.pow_le_pow_right two_pos (by nlinarith)
    rw [pow_add _ _ 2, pow_add _ k] at *
    grind
  exact (occam_query φ cS hS E0 (by rw [sq]; nlinarith [show 2 * (1 + 2 * v) ≤ v * v by nlinarith])).mono size

theorem log_is_small (c : ℕ) : UpExp (fun v : ℕ => c * (v.log2 + 1)) 0 := (UpExp.id.polylog_log2.upExp.add_const le_rfl 1).const_mul c

theorem le_floor_rpow {L n r s : ℕ} (hs : 0 < s) (h : L ^ s ≤ n ^ r) : L ≤ ⌊(n : ℝ) ^ ((r : ℝ) / s)⌋₊ :=
  Nat.le_floor ((le_rpow_iff L (Nat.cast_nonneg n) r hs).2 (by exact_mod_cast h))

end BlockCiphers.AnyShallowCipher
