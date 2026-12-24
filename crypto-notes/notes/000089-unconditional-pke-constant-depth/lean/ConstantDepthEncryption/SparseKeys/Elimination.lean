import ConstantDepthEncryption.SparseKeys.Correctness
import Shared.Complexity.PolyTime

/-!
# Gaussian elimination breaks both schemes with sparse keys (Section 11)

An encryption of 0 is made of sums of rows of the public key. Alice's key is orthogonal to every such sum, so whatever she
decrypts to 1 lies outside the row space. Eve tests for that, and finds the plaintext whenever Alice does.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Matrix

/-- A test that rejects every encryption of 0, and accepts whatever Alice decrypts to 1, errs no more often than she does. -/
private theorem guessingError_le {PK SK CT : Type} {E : Encryption PK SK Bool CT} {eve : PK × CT → Bool} {δ : ℝ}
    (zero : ∀ pk, ∀ c ∈ (E.enc pk false).support, eve (pk, c) = false)
    (one : ∀ keys ∈ E.gen.support, ∀ c, E.dec keys.2 c = some true → eve (keys.1, c) = true)
    (alice : ∀ keys ∈ E.gen.support, E.error keys true ≤ δ) :
    guessingError E eve false = 0 ∧ guessingError E eve true ≤ δ := by
  refine ⟨le_antisymm (E.gen.ex_le_const_support fun keys _ => ?_) (Law.pr_nonneg ..),
    E.gen.ex_le_const_support fun keys generated => ?_⟩
  · exact (Law.pr_eq_zero_iff.2 fun c mem => not_not.2 (zero keys.1 c mem)).le
  · exact ((E.enc keys.1 true).pr_mono fun c wrong right => wrong (one keys generated c right)).trans (alice keys generated)

/-- **The block scheme falls in polynomial time.** -/
theorem block_scheme_eliminated : Statements.BlockSchemeBrokenInPolynomialTime := by
  classical
  refine ⟨fun input => ¬∃ z, z ᵥ* input.2.1 = input.2.2, by polytime, fun t pos b => ?_⟩
  have : NeZero (2 * t) := ⟨by omega⟩
  have errors := guessingError_le (E := blockFamily t) (eve := fun view => ¬∃ z, z ᵥ* view.1 = view.2) (δ := 0)
    (fun A c mem => ?_) (fun keys generated c one => ?_) fun keys generated => (blockScheme_error generated true).le
  · cases b
    exacts [errors.1, le_antisymm errors.2 (Law.pr_nonneg ..)]
  · obtain ⟨ρ, rfl⟩ := mem_support_law.1 mem
    exact decide_eq_false (not_not.2 ⟨regularVector ρ, by ext; simp⟩)
  · refine decide_eq_true ?_
    rintro ⟨z, rfl : z ᵥ* keys.1 = c⟩
    exact zero_ne_one
      ((dotProduct_vecMul_of_kernel (blockScheme_kernel generated) z).symm.trans (of_decide_eq_true (Option.some.inj one)))

/-- **So does the candidate.** -/
theorem candidate_eliminated : Statements.CandidateBrokenInPolynomialTime := by
  classical
  refine ⟨fun input => ∃ i, ¬∃ z, z ᵥ* input.2.2.1 = input.2.2.2 i, by polytime, fun ℓ κ R => ?_⟩
  refine guessingError_le (E := candidate ℓ κ R) (fun B y mem => ?_) (fun keys generated y one => ?_)
    fun keys generated => (candidate_correct ℓ κ R keys generated).2.le
  · refine decide_eq_false (not_exists.2 fun i => not_not.2 ?_)
    obtain ⟨z, -, eq⟩ := Law.mem_support_map.1 (Law.mem_support_pi.1 mem i)
    exact ⟨z, eq⟩
  · obtain ⟨i, odd⟩ := of_decide_eq_true (Option.some.inj one)
    refine decide_eq_true ⟨i, ?_⟩
    rintro ⟨z, eq : z ᵥ* keys.1 = y i⟩
    rw [← eq, dotProduct_vecMul_of_kernel (candidate_keys generated).1] at odd
    exact zero_ne_one odd

end ConstantDepthEncryption
