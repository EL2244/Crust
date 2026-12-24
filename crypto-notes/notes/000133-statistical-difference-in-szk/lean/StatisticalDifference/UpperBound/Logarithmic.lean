import StatisticalDifference.UpperBound.Fast
import Shared.Cryptography.Efficient
import Shared.LinearAlgebra.GrowthTactic

/-!
# Thresholds that depend on the length

If the gap is at least `1 / poly(n)` and `R = O(log n)`, then `2 ^ O(R) · poly(1 / (α - β))` is a polynomial in `n`.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography Filter Shared

/-- Given `n`, a combination that separates `α n` from `β n` can be found in time polynomial in `n`. -/
def EfficientlySeparated (α β : ℕ → ℝ) : Prop := ∃ c : ℕ → Combination, PolyTime c ∧ ∀ n, (c n).Separates (α n) (β n)

/-- The same combinations serve for a wider gap. -/
theorem EfficientlySeparated.widen {α β α' β' : ℕ → ℝ} (h : EfficientlySeparated α β) (above : ∀ n, α n ≤ α' n)
    (below : ∀ n, β' n ≤ β n) : EfficientlySeparated α' β' :=
  let ⟨c, fast, separates⟩ := h
  ⟨c, fast, fun n Y P =>
    ⟨fun far => (separates n Y P).1 ((above n).trans far), fun near => (separates n Y P).2 (near.trans (below n))⟩⟩

theorem polyBounded_cost {t : ℕ → Thresholds} (gap : NoticeableGap (fun n => (t n).α) fun n => (t n).β)
    (small : Logarithmic fun n => R (t n).α (t n).β) : PolyBounded fun n => (t n).cost := by
  obtain ⟨b, gap⟩ := gap
  obtain ⟨c, small⟩ := small.exists_le
  refine ((PolyBounded.id.pow ⌈c⌉₊).mul (PolyBounded.id.pow b)).of_eventually_le ?_
  filter_upwards [gap, small, eventually_ge_atTop 1] with n gap small one
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 one
  have power : (2 : ℝ) ^ R (t n).α (t n).β ≤ n ^ ⌈c⌉₊ := by
    rw [← Real.le_logb_iff_rpow_le one_lt_two (pow_pos n0 _), Real.logb_pow]
    exact small.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 one)))
  exact Nat.ceil_le.2 ((div_le_div₀ (pow_pos n0 _).le power (one_div_pos.2 (pow_pos n0 b)) gap).trans_eq (by simp))

theorem efficientlySeparated_of_logarithmic {t : ℕ → Thresholds} (ht : PolyTime t)
    (gap : NoticeableGap (fun n => (t n).α) fun n => (t n).β) (small : Logarithmic fun n => R (t n).α (t n).β) :
    EfficientlySeparated (fun n => (t n).α) fun n => (t n).β :=
  let ⟨c, fast, _, separates⟩ := exists_fast_combination
  ⟨fun n => c (t n), (fast.ptime ht.ptime (pbound_of_polyBounded (polyBounded_cost gap small))).polyTime, fun _ => separates _⟩

/-- Both conditions hold if the gap is `Ω(1 / log n)`, since `R ≤ 1 / (α - β)`. -/
theorem efficientlySeparated_of_wide {t : ℕ → Thresholds} (ht : PolyTime t)
    (wide : Logarithmic fun n => 1 / ((t n).α - (t n).β : ℝ)) : EfficientlySeparated (fun n => (t n).α) fun n => (t n).β := by
  refine efficientlySeparated_of_logarithmic ht ⟨1, ?_⟩
    (wide.of_le (fun n => (t n).R_nonneg) (.of_forall fun n => R_le_inv_gap (t n).cast_bounds.1 (t n).cast_bounds.2.1))
  obtain ⟨c, wide⟩ := wide.exists_le
  filter_upwards [wide, show ∀ᶠ n : ℕ in atTop, c * Real.logb 2 n ≤ n by growth] with n le le'
  simpa using one_div_le_one_div_of_le (one_div_pos.2 (sub_pos.2 (t n).cast_bounds.2.1)) (le.trans le')

/-! ## Near one half -/

/-- The thresholds `1/2 ± 1 / (d + 4)`. -/
def Thresholds.aroundHalf (d : ℕ) : Thresholds :=
  have pos : (0 : ℚ) < 1 / (d + 4) := by positivity
  have small : (1 : ℚ) / (d + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left d.cast_nonneg)
  ⟨1 / 2 + 1 / (d + 4), 1 / 2 - 1 / (d + 4), by linarith, by linarith, by linarith⟩

theorem Thresholds.cast_aroundHalf (d : ℕ) :
    ((aroundHalf d).α : ℝ) = 1 / 2 + 1 / (d + 4) ∧ ((aroundHalf d).β : ℝ) = 1 / 2 - 1 / (d + 4) := by
  simp [aroundHalf]

/-- A function that is `O(log n)` lies, at every length, below one that is also easy to compute. -/
theorem Logarithmic.exists_polyTime {f : ℕ → ℝ} (h : Logarithmic f) :
    ∃ d : ℕ → ℕ, PolyTime d ∧ (∀ n, f n ≤ d n) ∧ Logarithmic fun n => d n + 4 := by
  obtain ⟨c, h⟩ := h.exists_le
  obtain ⟨N, h⟩ := eventually_atTop.1 h
  obtain ⟨a, large⟩ := exists_nat_ge c
  obtain ⟨b, start⟩ : ∃ b : ℕ, ∀ n ≤ N, f n ≤ b := ⟨_, fun n short =>
    Nat.ceil_le.1 (Finset.le_sup (f := fun n => ⌈f n⌉₊) (Finset.mem_range.2 (Nat.lt_succ_of_le short)))⟩
  refine ⟨fun n => a * (Nat.log 2 n + 1) + b, by polytime, fun n => ?_,
    (logarithmic_mul_logb (2 * a + b + 4)).of_le (fun _ => by positivity) ?_⟩ <;> push_cast
  · rcases le_or_gt n N with short | long
    · exact le_add_of_nonneg_of_le (by positivity) (start n short)
    · exact le_add_of_le_of_nonneg ((h n long.le).trans (mul_le_mul large (Real.logb_lt_natLog_two_add_one n).le
        (Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 (by omega))) a.cast_nonneg)) b.cast_nonneg
  · filter_upwards [show ∀ᶠ n : ℕ in atTop, 1 ≤ Real.logb 2 n by growth] with n one
    linarith [mul_le_mul_of_nonneg_left (Real.natLog_two_le_logb n) (a.cast_nonneg (α := ℝ)),
      le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ a + b + 4) one]

/-- Around one half, a gap of order `1 / log n` contains one that is computable, so nothing more has to be assumed about `ε`. -/
theorem efficientlySeparated_near_half {ε : ℕ → ℝ} (gap : ∀ n, 1 / 2 - ε n < 1 / 2 + ε n) (wide : Logarithmic fun n => 1 / ε n) :
    EfficientlySeparated (1 / 2 + ε ·) (1 / 2 - ε ·) := by
  obtain ⟨d, hd, above, logarithmic⟩ := wide.exists_polyTime
  have pos (n : ℕ) : (0 : ℝ) < d n + 4 := by positivity
  have inside (n : ℕ) : 1 / (d n + 4 : ℝ) ≤ ε n := (one_div_le (pos n) (by linarith [gap n])).2 (by linarith [above n])
  refine (efficientlySeparated_of_wide (t := fun n => .aroundHalf (d n)) (by polytime)
    (logarithmic.of_le (fun n => (one_div_pos.2 (sub_pos.2 (Thresholds.cast_bounds _).2.1)).le) (.of_forall fun n => ?_))).widen
    (fun n => ?_) fun n => ?_
  all_goals simp only [Thresholds.cast_aroundHalf]
  · have := one_div_pos.2 (pos n)
    exact (one_div_le (by linarith) (pos n)).2 (by linarith)
  all_goals linarith [inside n]

end StatisticalDifference
