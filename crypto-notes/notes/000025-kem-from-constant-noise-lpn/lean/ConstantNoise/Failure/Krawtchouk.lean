import ConstantNoise.Definitions.Strings
import Shared.Algebra.Codes.Krawtchouk
import Shared.Probability.Basic
import Shared.Probability.Fourier.Cube

/-!
# The product of the signs in a uniform set

If signs have the mean x, then the product of 27 of them, drawn without replacement, has a mean very close to x^27.
This mean is a Krawtchouk polynomial in x. The paper locates its roots; here we only follow the error through its
recurrence.
-/

noncomputable section
namespace ConstantNoise.Failure
open Finset Code Complexity

/-- The bias of the sum of a uniform set of `j` bits of `e`. -/
theorem ex_bitSign_sum {n j : ℕ} (le : j ≤ n) (e : Str n) :
    ((uniformSet n j).ex fun s => bitSign (∑ i ∈ s, e i)) = krawtchouk n j (hammingNorm e) / n.choose j := by
  have sphere := sum_sphere_bitSign e j
  rw [Fintype.card_fin] at sphere
  rw [uniformSet, unif_cond _ (by simpa using le), ex_unifOn, ← sphere]
  refine congrArg₂ (· / ·) ?_ (by simp)
  exact sum_nbij' (fun s i => if i ∈ s then 1 else 0) (fun y => univ.filter (y · ≠ 0)) (by simp [hammingNorm])
    (by simp [hammingNorm]) (by simp) (fun y _ => funext fun i => by rcases F2.eq_zero_or_one (y i) with h | h <;> simp [h])
    (by simp [dotProduct])

/-- A solution of the recurrence stays close to the powers of `x`. -/
theorem near_power {K : ℕ → ℝ} {n x B d : ℝ} (large : 400000 ≤ n) (hx : |x| ≤ B) (hB : 1 / 4 ≤ B) (d0 : 0 ≤ d)
    (hd : 1 - x ^ 2 = 2 * n * d * B ^ 2) (zero : K 0 = 1) (one : K 1 = x)
    (step : ∀ j < 26, (n - (j + 1 : ℕ)) * K (j + 2) = n * x * K (j + 1) - (j + 1 : ℕ) * K j) (j : ℕ) (hj : j ≤ 27) :
    |K j - x ^ j| ≤ j ^ 2 * d * B ^ j := by
  have B0 : 0 < B := by linarith
  have n0 : 0 < n := by linarith
  induction j using Nat.strong_induction_on with | _ j ih =>
  obtain _ | _ | j := j
  · simp [zero]
  · simpa [one] using mul_nonneg d0 B0.le
  have last := ih (j + 1) (by omega) (by omega)
  have before := ih j (by omega) (by omega)
  have recurrence := step j (by omega)
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have j25 : (j : ℝ) ≤ 25 := by exact_mod_cast (by omega : j ≤ 25)
  push_cast at last recurrence ⊢
  have room : 0 < n - (j + 1) := by linarith
  have error : (n - (j + 1)) * (K (j + 2) - x ^ (j + 2)) =
      n * x * (K (j + 1) - x ^ (j + 1)) - (j + 1) * (K j - x ^ j) - (j + 1) * (2 * n * d * B ^ 2) * x ^ j := by
    rw [← hd]; linear_combination recurrence
  have numbers : (j + 1) * j ^ 2 ≤ (n - (j + 1) * (j + 2) ^ 2) * B ^ 2 :=
    calc ((j : ℝ) + 1) * j ^ 2 ≤ (25 + 1) * 25 ^ 2 := by gcongr
      _ ≤ (400000 - (25 + 1) * (25 + 2) ^ 2) * B ^ 2 := by nlinarith only [hB]
      _ ≤ _ := by gcongr
  refine le_of_mul_le_mul_left ?_ room
  calc (n - (j + 1)) * |K (j + 2) - x ^ (j + 2)|
      = |(n - (j + 1)) * (K (j + 2) - x ^ (j + 2))| := by rw [abs_mul, abs_of_pos room]
    _ ≤ n * |x| * |K (j + 1) - x ^ (j + 1)| + (j + 1) * |K j - x ^ j| + (j + 1) * (2 * n * d * B ^ 2) * |x| ^ j := by
      rw [error]
      refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans_eq ?_
      simp only [abs_mul, abs_pow, abs_two, abs_of_pos n0, abs_of_pos B0, abs_of_nonneg d0,
        abs_of_nonneg (add_nonneg j0 zero_le_one)]
    _ ≤ n * B * ((j + 1) ^ 2 * d * B ^ (j + 1)) + (j + 1) * (j ^ 2 * d * B ^ j) + (j + 1) * (2 * n * d * B ^ 2) * B ^ j := by
      gcongr
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_right numbers (by positivity : 0 ≤ d * B ^ j)
      simp only [pow_succ B (j + 1), pow_succ B j]
      linarith only [this]

/-- The mean of the product of the signs in a uniform set of 27 rows. -/
theorem abs_ex_bitSign_sum_sub_pow_le {n : ℕ} (large : 400000 ≤ n) (e : Str n) {x B : ℝ}
    (mean : ∑ i, bitSign (e i) = n * x) (hx : |x| ≤ B) (hB : 1 / 4 ≤ B) (B1 : B ≤ 1) :
    |((uniformSet n 27).ex fun s => bitSign (∑ i ∈ s, e i)) - x ^ 27| ≤ 364.5 * (1 - x ^ 2) * B ^ 25 / n := by
  have large' : (400000 : ℝ) ≤ n := by exact_mod_cast large
  have n0 : (0 : ℝ) < n := by linarith
  have B0 : 0 < B := by linarith
  have x1 : 0 ≤ 1 - x ^ 2 := by nlinarith [abs_le.1 (hx.trans B1)]
  have choose_ne (j : ℕ) (hj : j ≤ 27) : (n.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have choose_succ (j : ℕ) (hj : j ≤ 27) : (n.choose (j + 1) : ℝ) * (j + 1) = n.choose j * (n - j) := by
    rw [← Nat.cast_sub (by omega)]; exact_mod_cast Nat.choose_succ_right_eq n j
  have light : hammingNorm e ≤ n := hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin n)
  have weight : (n : ℝ) - 2 * hammingNorm e = n * x := by
    have sign (b : F2) : bitSign b = 1 - 2 * if b ≠ 0 then 1 else 0 := by
      rcases F2.eq_zero_or_one b with rfl | rfl <;> norm_num
    simp only [← mean, sign, sum_sub_distrib, ← mul_sum, sum_boole, hammingNorm]
    simp
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℝ, ∀ j, K j = krawtchouk n j (hammingNorm e) / n.choose j := ⟨_, fun _ => rfl⟩
  have undo (j : ℕ) (hj : j ≤ 27) : krawtchouk n j (hammingNorm e) = K j * n.choose j := by
    rw [hK, div_mul_cancel₀ _ (choose_ne j hj)]
  have step (j : ℕ) (hj : j < 26) : (n - (j + 1 : ℕ)) * K (j + 2) = n * x * K (j + 1) - (j + 1 : ℕ) * K j := by
    have h := krawtchouk_add_two light j
    rw [weight, undo j (by omega), undo (j + 1) (by omega), undo (j + 2) (by omega)] at h
    have next : (n.choose (j + 2) : ℝ) * _ = _ := choose_succ (j + 1) (by omega)
    push_cast at next ⊢
    refine mul_left_cancel₀ (choose_ne (j + 1) (by omega)) ?_
    linear_combination h - K (j + 2) * next + K j * choose_succ j (by omega)
  have bound := near_power (K := K) (d := (1 - x ^ 2) / (2 * n * B ^ 2)) large' hx hB (by positivity) (by field_simp)
    (by simp [hK]) (by rw [hK, krawtchouk_one light, weight, Nat.choose_one_right]; field_simp) step 27 le_rfl
  rw [ex_bitSign_sum (by omega), ← hK]
  refine bound.trans_eq ?_
  push_cast
  field_simp
  ring

end ConstantNoise.Failure
