import AlekhnovichSize.Definitions
import AlekhnovichSize.Background.Circuits
import AlekhnovichSize.Background.Sparse

/-!
# Increasing the weight (Appendix B.1)

A decoder for a uniform error of weight `t` can be made to find any fixed error of weight at most `t`, as long as the matrix is
uniform and independent of the error. Add known errors until the weight is `t`, and permute the positions at random.

The paper adds a uniform vector of a suitable weight. Here we flip the first `j` bits. As `j` runs from `0` to `n`, the weight moves
in steps of one from `s` to `n - s`, so it passes through `t`.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Finset Matrix

variable {n r s t T : ℕ} {ε : ℝ}

/-- The string that begins with `j` ones and goes on with zeros. -/
def leadingOnes (n j : ℕ) : Str n := fun i => if i.val < j then 1 else 0

theorem exists_leadingOnes {e : Str n} (light : hammingNorm e ≤ t) (half : 2 * t ≤ n) :
    ∃ j ≤ n, hammingNorm (e + leadingOnes n j) = t := by
  have step {j} (lt : j < n) : hammingNorm (e + leadingOnes n (j + 1)) ≤ hammingNorm (e + leadingOnes n j) + 1 := by
    rw [← add_add_cancel_left (leadingOnes n j) (leadingOnes n (j + 1)), ← add_assoc]
    refine (hammingNorm_add_le _ _).trans (Nat.add_le_add_left (hammingNorm_le_card (s := {⟨j, lt⟩}) fun i hi => ?_) _)
    have : i.val < j + 1 ↔ i.val < j := by have : i.val ≠ j := fun h => hi (mem_singleton.2 (Fin.ext h)); omega
    simp only [Pi.add_apply, leadingOnes, this, F2.module_add_self]
  have last : hammingNorm (e + leadingOnes n n) + hammingNorm e = n := by
    have (b : F2) : b + 1 ≠ 0 ↔ b = 0 := by revert b; decide
    simpa only [hammingNorm, Pi.add_apply, leadingOnes, Fin.is_lt, ite_true, this, Fintype.card_fin]
      using card_zero_add_hammingNorm e
  by_contra! skips
  have below (j) (le : j ≤ n) : hammingNorm (e + leadingOnes n j) < t := by
    induction j with
    | zero => exact lt_of_le_of_ne (by rwa [show leadingOnes n 0 = 0 from rfl, add_zero]) (skips 0 le)
    | succ j ih => exact lt_of_le_of_ne ((step le).trans (ih (by omega))) (skips _ le)
  have := below n le_rfl
  omega

/-- **Increasing the weight.** A decoder for uniform errors of weight `t` gives one for each fixed error of weight at most `t`. -/
theorem exists_decoder_for_lighter {decode : Matrix (Fin r) (Fin n) F2 × Str r → Str n} (small : HasCirc decode T)
    (half : 2 * t ≤ n) (rows : r ≤ n) :
    ∃ R : Randomized (Matrix (Fin r) (Fin n) F2 × Str r) (Str n), HasGates R (5 * (n ^ 5 + T)) ∧ ∀ e, hammingNorm e ≤ t →
      ((SD n r t).pr fun p => decode p.1 = p.2) / (n + 1) ≤ (unif _).ex fun H => R.pr fun f => f (H, H *ᵥ e) = e := by
  let attempt (w : Str n) (π : Equiv.Perm (Fin n)) (p : Matrix (Fin r) (Fin n) F2 × Str r) : Str n :=
    decode (p.1.submatrix id π, p.2 + p.1 *ᵥ w) ∘ π.symm + w
  refine ⟨(unif (Fin (n + 1))).bind fun j => law (attempt (leadingOnes n j)), fun f hf => ?_, fun e light => ?_⟩
  · obtain ⟨j, -, hj⟩ := Law.mem_support_bind.1 hf
    obtain ⟨π, rfl⟩ := mem_support_law.1 hj
    unfold attempt
    circuit [small]
  obtain ⟨j, le, weight⟩ := exists_leadingOnes light half
  -- With the errors `w` added, the decoder sees a uniform instance of weight `|e + w|`.
  have sees (w) : ((unif _).ex fun H => (law (attempt w)).pr fun f => f (H, H *ᵥ e) = e) =
      (SD n r (hammingNorm (e + w))).pr fun p => decode p.1 = p.2 := by
    simp only [SD, syndromeDecoding, ← law_perm_eq_fixedWeight, Law.pr_bind, Law.pr_map, pr_law]
    simp only [Law.pr_eq, Law.ex_comm (unif (Matrix (Fin r) (Fin n) F2))]
    refine Law.ex_congr _ fun π => Eq.trans ?_ (ex_unif_comp (Noise.law_submatrix Function.injective_id π.injective) _)
    refine Law.ex_congr _ fun H => if_congr ?_ rfl rfl
    have syndrome : H.submatrix id π *ᵥ ((e + w) ∘ π) = H *ᵥ e + H *ᵥ w := by
      rw [submatrix_mulVec_equiv, Function.comp_assoc, π.self_comp_symm]
      exact mulVec_add H e w
    rw [syndrome, ← Equiv.comp_symm_eq, ← add_left_inj w, add_add_cancel_right]
  simp only [Law.pr_bind, Law.ex_comm (unif (Matrix (Fin r) (Fin n) F2)), sees]
  refine le_trans (le_of_eq ?_) (Law.mass_mul_le_ex _ (fun _ => Law.pr_nonneg _ _) ⟨j, by omega⟩)
  simp [mass_unif, weight, div_eq_inv_mul]

/-- More errors are at least as hard to find, up to a polynomial factor. -/
theorem hard_with_more_errors (hard : Unpredictable (SD n r s) (5 * (n ^ 5 + T)) ε) (le : s ≤ t) (half : 2 * t ≤ n)
    (rows : r ≤ n) : Unpredictable (SD n r t) T ((n + 1) * ε) := by
  intro decode small
  obtain ⟨R, gates, finds⟩ := exists_decoder_for_lighter small half rows
  rw [← div_le_iff₀' (by positivity)]
  calc _ ≤ (fixedWeight n s).ex fun e => (unif _).ex fun H => R.pr fun f => f (H, H *ᵥ e) = e :=
        Law.const_le_ex_support _ fun e he => finds e (((mem_support_fixedWeight (by omega)).1 he).trans_le le)
    _ = R.ex fun f => (SD n r s).pr fun p => f p.1 = p.2 := by
        rw [Law.ex_comm]
        exact Law.ex_comm (SD n r s) R fun p f => open Classical in @ite _ (f p.1 = p.2) (propDecidable _) 1 0
    _ ≤ ε := Law.ex_le_const_support _ fun f hf => hard f (gates f hf)

end AlekhnovichSize
