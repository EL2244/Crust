import StatisticalDifference.LowerBound
import StatisticalDifference.Oracle.Diagonalization
import StatisticalDifference.Oracle.Membership
import Shared.LinearAlgebra.GrowthTactic

/-!
# Relative to an oracle, `1 / log n` is the limit (Corollary 5.4)

If `R / log n` is unbounded, then `2 ^ Ω(R)` queries are more than polynomially many, and the diagonalization gives an oracle.
If it is bounded, the zero-knowledge proof works relative to every oracle.

We diagonalize against pairs of samplers, where the paper has machines that print pairs of circuits, and we plant functions on
`O(log n)` bits, where it has `n ^ (1/3)`.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography Filter Real Shared

/-- Theorem 7.2, applied to functions on `m = O(log n)` bits. Only infinitely many lengths need satisfy its conditions. -/
theorem needsManyQueries_of_frequently {α β : ℕ → ℝ} (gap : NoticeableGap α β)
    (large : ∀ c : ℕ, ∃ᶠ n : ℕ in atTop, 0 ≤ β n ∧ α n ≤ 1 ∧ c * logb 2 n ≤ R (α n) (β n)) : NeedsManyQueries α β := by
  intro p q hp hq
  obtain ⟨m₀, bound⟩ := reduction_lower_bound
  obtain ⟨k, gap⟩ := gap
  obtain ⟨d, few⟩ := polyBounded_iff_eventually.1 (show PolyBounded fun n => 3 * q n + n ^ k + 1 by fun_prop)
  have fits : ∀ᶠ n in atTop, p (16 * (m₀ + Nat.clog 2 (n ^ d))) ≤ n := by growth
  obtain ⟨n, ⟨nonneg, le_one, large⟩, gap, few, fits, pos⟩ :=
    ((large (128 * d)).and_eventually (gap.and (few.and (fits.and (eventually_gt_atTop 0))))).exists
  replace pos : (0 : ℝ) < n := Nat.cast_pos.2 pos
  replace few : 3 * (q n : ℝ) + n ^ k + 1 ≤ n ^ d := by exact_mod_cast few
  -- Both terms of the lower bound are at least `n ^ d`.
  have first : (n : ℝ) ^ d ≤ 2 ^ (R (α n) (β n) / 128) := by
    rw [← logb_le_iff_le_rpow one_lt_two (by positivity), logb_pow]
    push_cast at large
    linarith
  have second : (n : ℝ) ^ d ≤ 2 ^ (((16 * (m₀ + Nat.clog 2 (n ^ d)) : ℕ) : ℝ) / 16) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num), rpow_natCast]
    exact_mod_cast (Nat.le_pow_clog one_lt_two (n ^ d)).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ m₀))
  have := pow_pos pos k
  have := (q n).cast_nonneg (α := ℝ)
  refine ⟨n, _, fits, fun reduction => ?_⟩
  have many := bound _ (by omega) _ _ _ _ nonneg le_one ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans gap)
    (by linarith) reduction
  rcases min_le_iff.1 many with le | le <;> linarith

theorem frequently_lt_of_not_logarithmic {f : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ f n) (h : ¬ Logarithmic f) (c : ℝ) :
    ∃ᶠ n : ℕ in atTop, c * logb 2 n < f n :=
  (not_eventually.1 fun small => h ((logarithmic_mul_logb c).of_le nonneg small)).mono fun _ => not_le.1

/-- **Corollary 5.4.** -/
theorem oracle_separation : OracleSeparation := fun _ _ gap valid noticeable unbounded =>
  (needsManyQueries_of_frequently noticeable fun c =>
    (frequently_lt_of_not_logarithmic (fun n => R_nonneg (valid n).1 (gap n) (valid n).2) unbounded c).mono
      fun n lt => ⟨(valid n).1, (valid n).2, lt.le⟩).exists_oracle gap

theorem oracle_dichotomy : OracleDichotomy := by
  intro t computable α β noticeable
  refine ⟨fun always => by_contra fun unbounded => ?_, fun small O =>
    (efficientlySeparated_of_logarithmic computable noticeable small).inSZKWith O _⟩
  obtain ⟨O, outside⟩ := oracle_separation α β (fun n => Rat.cast_lt.2 (t n).gap)
    (fun n => (t n).cast_bounds.imp_right And.right) noticeable unbounded
  exact outside (always O)

/-! ## Thresholds away from 0 and 1 -/

/-- Here `R` is of the order of the inverse of the gap. Where the gap is below `1 / n`, we widen it to that. -/
theorem needsManyQueries_of_small_gap {α β : ℕ → ℝ} {δ : ℝ} (gap : ∀ n, β n < α n) (pos : 0 < δ)
    (away : ∀ n, 2 * δ ≤ α n ∧ β n ≤ 1 - 2 * δ) (unbounded : ¬ Logarithmic fun n => 1 / (α n - β n)) : NeedsManyQueries α β := by
  let γ (n : ℕ) : ℝ := max (α n - β n) (1 / n)
  have wider (n : ℕ) : α n - β n ≤ γ n := le_max_left ..
  refine (needsManyQueries_of_frequently (α := fun n => β n + γ n) (β := β) ⟨1, .of_forall fun n => ?_⟩ fun c => ?_).mono
    (fun n => by linarith [wider n]) fun _ => le_rfl
  · rw [pow_one, add_sub_cancel_left]
    exact le_max_right ..
  obtain ⟨K, large⟩ := exists_nat_ge (max (1 / δ) (c / δ ^ 2))
  have long : ∀ᶠ n : ℕ in atTop, 1 ≤ logb 2 n ∧ K * logb 2 n < n := by growth
  refine ((frequently_lt_of_not_logarithmic (fun n => (one_div_pos.2 (sub_pos.2 (gap n))).le) unbounded K).and_eventually
    long).mono fun n ⟨lt, one, lt'⟩ => ?_
  have narrow : K * logb 2 n < 1 / γ n := by
    rcases max_choice (α n - β n) (1 / n) with eq | eq <;> simpa only [γ, eq, one_div_one_div]
  have γ0 : 0 < γ n := by linarith [gap n, wider n]
  have small : γ n ≤ δ := (one_div_le_one_div pos γ0).1
    (by linarith [le_of_max_le_left large, le_mul_of_one_le_right (K.cast_nonneg (α := ℝ)) one])
  have low : δ ≤ β n := by linarith [(away n).1, wider n]
  have high : β n + γ n ≤ 1 - δ := by linarith [(away n).2]
  refine ⟨by linarith, by linarith, le_trans ?_ (le_R pos low (by linarith) high)⟩
  rw [add_sub_cancel_left, ← mul_one_div (δ ^ 2), ← div_le_iff₀' (by positivity), mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_right (le_of_max_le_right large) (zero_le_one.trans one)).trans narrow.le

theorem oracle_small_gap : OracleSmallGap := fun _ _ gap _ pos away unbounded =>
  (needsManyQueries_of_small_gap gap (half_pos pos)
    (fun n => ⟨by linarith [(away n).1, gap n], by linarith [(away n).2, gap n]⟩) unbounded).exists_oracle gap

theorem oracle_near_one_half : OracleNearOneHalf := fun ε gap => by
  refine ⟨fun always => ?_, fun wide O => (efficientlySeparated_near_half gap wide).inSZKWith O gap⟩
  have wide : Logarithmic fun n => 1 / (1 / 2 + ε n - (1 / 2 - ε n)) := by_contra fun unbounded =>
    let ⟨O, outside⟩ := (needsManyQueries_of_small_gap (δ := 1 / 4) gap (by norm_num)
      (fun n => ⟨by linarith [gap n], by linarith [gap n]⟩) unbounded).exists_oracle gap
    outside (always O)
  exact (wide.const_mul_left 2).congr_left fun n => by ring

end StatisticalDifference
