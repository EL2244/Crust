import PermutedCodes.Interpolation.Columns
import Shared.Algebra.Codes.Volume

/-!
# Error patterns

At a low noise rate the likely error patterns of a column number only `ξ ^ T`, with `ξ` close to 1. If `T` is a large
multiple of `log N`, the number `N` of columns has the same bound. So everything that a test guesses costs a power
of `ξ ^ T`.
-/

noncomputable section

namespace PermutedCodes

open Complexity Finset

variable (K : Type) [Field K] [Fintype K]

open Classical in
/-- The error patterns of weight at most `R`. -/
def errors (ι : Type) [Fintype ι] (R : ℕ) : Finset (ι → K) := {e | hammingNorm e ≤ R}

theorem card_errors (ι : Type) [Fintype ι] (R : ℕ) :
    #(errors K ι R) = Code.ballVolume (Fintype.card K) (Fintype.card ι) R := by
  classical
  exact Code.card_hammingNorm_le R

/-- The bound (6.3), with `θ = s⁻ʳ`, for errors in at most one entry out of `r`. -/
theorem card_errors_le (ι : Type) [Fintype ι] (r : ℕ) {s ξ : ℝ} (hs : 1 ≤ s)
    (hξ : (1 + (Fintype.card K - 1 : ℕ) * (s ^ r)⁻¹) * s ≤ ξ) : #(errors K ι (Fintype.card ι / r)) ≤ ξ ^ Fintype.card ι := by
  rw [card_errors]
  generalize Fintype.card ι = T, Fintype.card K = q at *
  have pos : 0 < s := by linarith
  have ball :=
    Code.ballVolume_mul_pow_le q T (T / r) (z := (s ^ r)⁻¹) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hs))
  rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at ball
  refine ball.trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) hξ T))
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (Nat.mul_div_le T r)) (by positivity)

variable {K} in
theorem sub_mem_errors [DecidableEq K] {ι : Type} [Fintype ι] {R : ℕ} {y a : ι → K} :
    (fun t => y t - a t) ∈ errors K ι R ↔ hammingDist y a ≤ R := by
  simp [errors, hammingNorm, hammingDist, sub_eq_zero]

theorem le_pow_height {k : ℕ} {ξ : ℝ} (pos : 0 ≤ ξ) (h : 2 ≤ ξ ^ k) (N : ℕ) : N ≤ ξ ^ height k N := by
  refine le_of_pow_le_pow_left₀ (n := k) (by rintro rfl; norm_num at h) (pow_nonneg pos _) ?_
  calc (N : ℝ) ^ k ≤ 2 ^ height k N := mod_cast pow_le_two_pow_height k N
    _ ≤ (ξ ^ k) ^ height k N := pow_le_pow_left₀ zero_le_two h _
    _ = _ := pow_right_comm ..

theorem ptime_errors [Coded K] {α : Type} {e : α → Tree} {ι : α → Type} [∀ x, Fintype (ι x)] [∀ x, Coded (ι x)]
    {R : α → ℕ} (hι : Listed e ι) (short : PBound e fun x => 2 ^ Fintype.card (ι x)) (hR : PTime e R) :
    PTime e fun x => errors K (ι x) (R x) := by
  have : Listed e fun x => ι x → K := .tables hι short
  polytime

end PermutedCodes
