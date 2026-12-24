import DualDistance.Explicit.Multipliers
import DualDistance.RankTests

/-!
# The test for the explicit system

Take `𝓑 = 𝓑_c` with `c = q / 2 - 4r`. On each star, its members have weight a little less than half the number of
points. So the product of two of them sums to zero, and `𝓑, 𝓑` is a rank test. For the same reason, each is zero on the
star or nonzero on more than half of it, so the rank of a uniform word is nearly the dimension of `𝓑`, which is nearly
`3M / 16`.
-/

noncomputable section
namespace DualDistance.Explicit
open Cryptography Finset Real
variable {F : Type} {r m : ℕ} [Field F] [Fintype F] [SquareField F r] (S : Unrolled F r m)

/-- The degree `c = q / 2 - 4r`. -/
def testDegree (r : ℕ) : ℕ := r ^ 2 / 2 - 4 * r

theorem testDegree_spec (hr : 32 ≤ r) (even : Even r) : Even (testDegree r) ∧ 2 * testDegree r + 8 * r = r ^ 2 := by
  obtain ⟨s, hs⟩ := even.two_dvd
  have : r ^ 2 = 4 * s ^ 2 := by rw [hs]; ring
  have : 8 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r (by omega)
  rw [Nat.even_iff, testDegree]
  omega

/-- The space `𝓑`. -/
abbrev testSpace : LinearCode F (Fin S.M) := lowWeight S (testDegree r)

variable (hr : 32 ≤ r)
include hr

/-- On a star, the members of `𝓑` have weight at most `(r³ - r²) / 2`. -/
theorem two_mul_weight_le (even : Even r) : 2 * (r * testDegree r + 3 * r * (r + 1)) + r ^ 2 ≤ r ^ 3 := by
  have := congrArg (r * ·) (testDegree_spec hr even).2
  nlinarith

theorem le_dim_testSpace : (3 / 16 - 3 / r : ℝ) * S.M ≤ (testSpace S).dim := by
  obtain ⟨even, eq⟩ := testDegree_spec hr (SquareField.even F)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ S.M.cast_nonneg) (le_dim_lowWeight S even (by omega))
  have eq : (2 * testDegree r + 8 * r : ℝ) = r ^ 2 := by exact_mod_cast eq
  have pos : (0 : ℝ) < r := by positivity
  rw [show (testDegree r / r ^ 2 : ℝ) = 1 / 2 - 4 * (r : ℝ)⁻¹ by field_simp; linarith, div_eq_mul_inv 3 (r : ℝ)]
  linarith [sq_nonneg (r : ℝ)⁻¹]

/-- By Lemma 4.1(b), the pair `𝓑, 𝓑` is a rank test. -/
theorem isRankTest : S.IsRankTest (testSpace S) (testSpace S) := fun β hβ β' hβ' x => by
  obtain ⟨d, g, rfl⟩ := S.exists_var x
  rw [S.sum_star]
  refine Curve.sum_eq_zero ((Curve.weight F r).mul_mem_of_le (hβ d g) (hβ' d g) ?_)
  have := two_mul_weight_le hr (SquareField.even F)
  norm_cast
  omega

open Classical in
/-- By Lemma 4.1(a), the stars of one direction can serve as the blocks of Lemma 3.2, with `γ = 1 / (2r)`. -/
theorem heavyOnBlocks : HeavyOnBlocks (testSpace S) (S.block 0) (1 / (2 * r)) := fun β hβ e he => by
  have star : ({i | S.block 0 i = S.block 0 e} : Finset _) = S.star (S.var 0 (S.equation e)) :=
    Finset.ext fun i => mem_filter.trans ((and_iff_right (mem_univ i)).trans S.block_eq_iff)
  have zeros : #{i ∈ S.star (S.var 0 (S.equation e)) | β i = 0} ≤ r * testDegree r + 3 * r * (r + 1) := by
    rw [card_filter, S.sum_star, ← card_filter]
    exact Curve.card_zeros_le (by exact_mod_cast hβ 0 (S.equation e)) fun zero => he (by simpa using congrFun zero 1)
  have split := card_filter_add_card_filter_not (s := S.star (S.var 0 (S.equation e))) (β · = 0)
  rw [← filter_filter, star]
  rw [S.card_star, Curve.card] at split ⊢
  have pos : (0 : ℝ) < r := by positivity
  rw [show (1 / 2 + 1 / (2 * r) : ℝ) * (r ^ 3 : ℕ) = (r ^ 3 + r ^ 2) / 2 by push_cast; field_simp, div_le_iff₀ two_pos]
  have := two_mul_weight_le hr (SquareField.even F)
  norm_cast
  omega

/-- A uniform word rarely has rank `(3/16 - 4/r) M` or less. -/
theorem pr_syndromeRank_le {η : ℝ} (hη : η ≤ 3 / 16 - 4 / r) :
    ((unif (Str S.M)).pr fun y => syndromeRank (testSpace S) (testSpace S) y ≤ η * S.M) ≤ exp (-(2 / r ^ 3) * S.M) := by
  classical
  have large : (32 : ℝ) ≤ r := by exact_mod_cast hr
  have tail := (heavyOnBlocks S hr).pr_syndromeRank_le (by positivity) (by gcongr; linarith) (S.M / r)
  have blocks := S.card_blocks 0
  rw [Nat.card_eq_fintype_card, Curve.card] at blocks
  generalize Fintype.card (group F r m ⧸ (move F r m 0).range) = n at tail blocks
  have small : 3 / (1 / (2 * r) : ℝ) ≤ exp (r / 2 - 2) := calc
    _ ≤ (1 + 1) ^ 8 * (r / 8 + 1 : ℝ) := by rw [one_div, div_inv_eq_mul]; linarith
    _ ≤ exp 1 ^ 8 * exp (r / 8) := by gcongr <;> exact add_one_le_exp _
    _ ≤ _ := by rw [← exp_nat_mul, ← exp_add, exp_le_exp]; push_cast; linarith
  calc _ ≤ _ := Law.pr_mono _ fun y low => show (_ : ℝ) ≤ (testSpace S).dim - S.M / r by
        have := le_dim_testSpace S hr
        have := mul_le_mul_of_nonneg_right hη S.M.cast_nonneg
        simp only [div_eq_mul_inv] at *
        exact low.trans (by linarith)
    _ ≤ _ := tail
    _ ≤ exp (r / 2 - 2) ^ n / exp (1 / (2 * r) * (S.M / r)) := by gcongr
    _ = _ := by
      rw [← exp_nat_mul, ← exp_sub, ← blocks]
      congr 1
      push_cast
      field_simp
      ring

end DualDistance.Explicit
