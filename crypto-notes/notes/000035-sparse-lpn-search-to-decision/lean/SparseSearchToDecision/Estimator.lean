import SparseSearchToDecision.Estimator.Light
import SparseSearchToDecision.Estimator.Predictor
import SparseSearchToDecision.Estimator.Variance

/-!
# Some part of every predictor can be measured (Section 5)

The hybrid argument turns the distinguisher into a predictor `h` with an edge of `b ^ (-L / 2)` (`exists_predictor`). On
short lists, the error can be far larger than this edge. But the error comes from components of higher degree, and if
they are that strong, then they can be measured instead.

To find a measurable component, weigh the degree `j` by `β ^ j`, where `β` is somewhat less than `1 / b`. The total `Φ`
is at least `b ^ -L`, thanks to the edge, while the degrees above `L` contribute much less than that. So

* the *signal*, which is the weight in degrees at most `L` and away from covers, is nearly all of `Φ` (`signal_ge`), and
* the *error*, which by Lemma 5.5 is the growth of `Φ` under a small increase of `β`, is a small part of it
  (`error_le`).
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n k t b L : ℕ} [NeZero n]

/-- The paper's `Φ(β)`: the noise stability of `h`, on average over the key and the target. -/
def Positions.meanStability (model : Positions) (P : Predicate k) (h : Tuple n k → (ι → Sample n k) → ℝ) (β : ℝ) : ℝ :=
  (unif (Str n)).ex fun x => (model.tuple n k).ex fun a => stability (model.sample P x) (h a) β

variable {model : Positions} {P : Predicate k} {h : Tuple n k → (ι → Sample n k) → ℝ} {β χ : ℝ}

namespace Estimator

/-! ## The powers of `β = 1 / (32 χ b)` -/

theorem beta_pos (b_pos : 0 < b) (one_le : 1 ≤ χ) (hβ : β = 1 / (32 * χ * b)) : 0 < β := by
  rw [hβ]
  positivity

theorem beta_le (b_pos : 0 < b) (one_le : 1 ≤ χ) (hβ : β = 1 / (32 * χ * b)) : β ≤ 1 / 32 := by
  rw [hβ]
  refine one_div_le_one_div_of_le (by norm_num) ?_
  linarith [one_le_mul_of_one_le_of_one_le one_le (Nat.one_le_cast.2 b_pos)]

/-- Above the degree `L`, even the powers of `2 β` are far below `b ^ -L`. -/
theorem high_power_le (b_pos : 0 < b) (one_le : 1 ≤ χ) (hβ : β = 1 / (32 * χ * b)) {j : ℕ} (high : L < j) :
    χ * (2 * β) ^ j ≤ 1 / b ^ L / 16 := by
  have pos : 0 < 2 * β := by linarith [beta_pos b_pos one_le hβ]
  have inverse_le : 1 / (b : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (Nat.one_le_cast.2 b_pos)
  have scaled : χ * (2 * β) = 1 / b / 16 := by
    rw [div_div, eq_div_iff (by positivity)]
    linarith [(eq_div_iff (by positivity)).1 hβ]
  have base : 2 * β ≤ 1 / b := by linarith [le_mul_of_one_le_left pos.le one_le]
  calc χ * (2 * β) ^ j ≤ χ * (2 * β) ^ (L + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le (base.trans inverse_le) high) (by positivity)
    _ = (2 * β) ^ L * (χ * (2 * β)) := by ring
    _ ≤ (1 / b) ^ L * (1 / 16) :=
        mul_le_mul (pow_le_pow_left₀ pos.le base L) (by linarith) (by linarith) (by positivity)
    _ = 1 / b ^ L / 16 := by rw [one_div_pow, mul_one_div]

/-- The increase of `β` in Lemma 5.5 changes the low powers by a small fraction, and leaves the high powers tiny. -/
theorem power_growth_le {K : ℝ} (b_pos : 0 < b) (L_pos : 0 < L) (one_le : 1 ≤ χ) (hβ : β = 1 / (32 * χ * b))
    (long : 2 ^ 11 * χ ^ 2 * b * L ≤ K) (j : ℕ) :
    χ * ((β + (1 + β) / K) ^ j - β ^ j) ≤ 1 / 16 * β ^ j + 1 / b ^ L / 16 := by
  have β_pos := beta_pos b_pos one_le hβ
  have K_pos : 0 < K := lt_of_lt_of_le (by positivity) long
  have χ_pos : 0 < χ := by positivity
  -- The increase is by a factor of at most `1 + u`.
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / (32 * χ * L) := ⟨_, rfl⟩
  have u_pos := beta_pos L_pos one_le hu
  have u_unit : u * (32 * χ * L) = 1 := (eq_div_iff (by positivity)).1 hu
  have increase : (1 + β) / K ≤ β * u := (div_le_iff₀ K_pos).2 <|
    calc 1 + β ≤ 2 * (β * (32 * χ * b)) * (u * (32 * χ * L)) := by
          rw [u_unit, (eq_div_iff (by positivity)).1 hβ]
          linarith [beta_le b_pos one_le hβ]
      _ = β * u * (2 ^ 11 * χ ^ 2 * b * L) := by ring
      _ ≤ β * u * K := mul_le_mul_of_nonneg_left long (by positivity)
  obtain low | high := le_or_gt j L
  · have small : L * u ≤ 1 := by linarith [le_mul_of_one_le_left (show 0 ≤ L * u by positivity) one_le]
    calc _ ≤ χ * ((β * (1 + u)) ^ j - β ^ j) := by gcongr; linarith
      _ ≤ χ * (β ^ j * (1 + 2 * L * u) - β ^ j) := by
          rw [mul_pow]
          gcongr
          exact (pow_le_pow_right₀ (by linarith) low).trans
            (by linarith [Real.one_add_pow_le_one_add_two_mul u_pos.le small])
      _ = 1 / 16 * β ^ j := by linear_combination 1 / 16 * β ^ j * u_unit
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have doubled : β * u ≤ β := mul_le_of_le_one_right β_pos.le (by linarith [beta_le L_pos one_le hu])
    calc _ ≤ χ * ((2 * β) ^ j - 0) := by gcongr; exacts [by linarith, by positivity]
      _ ≤ 1 / b ^ L / 16 := by rw [sub_zero]; exact high_power_le b_pos one_le hβ high
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-! ## Signal and error, for one key and one target -/

/-- A bound on the coefficient of each degree gives a bound on the weighted sum. -/
theorem sum_weight_le {Z : Type} (μ : Law Z) (g : (ι → Z) → ℝ) (c : ℕ → ℝ) {u v : ℝ}
    (each : ∀ j, c j ≤ u * β ^ j + v) :
    ∑ S : Finset ι, c #S * weight μ g S ≤ u * stability μ g β + v * (μ.iid ι).ex fun z => g z ^ 2 := by
  rw [← EfronStein.parseval, stability, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun S _ => (mul_le_mul_of_nonneg_right (each #S) (EfronStein.weight_nonneg _ g S)).trans_eq (by ring)

/-- **The error is small.** Even `χ` times the total variance of the estimators is a small part of `Φ + b ^ -L`. -/
theorem error_le {Z : Type} [Finite Z] (μ : Law Z) (g : (ι → Z) → ℝ) {K : Type} [Fintype K] [Nonempty K]
    (b_pos : 0 < b) (L_pos : 0 < L) (one_le : 1 ≤ χ) (hβ : β = 1 / (32 * χ * b))
    (long : 2 ^ 11 * χ ^ 2 * b * L ≤ Fintype.card K) :
    χ * ∑ S : Finset ι, β ^ #S * ((μ.iid ι).ex fun z => (lists μ ι K).variance (plugIn g S z)) ≤
      1 / 16 * stability μ g β + 1 / b ^ L / 16 * (μ.iid ι).ex fun z => g z ^ 2 :=
  calc _ = χ * (stability μ g (β + (1 + β) / Fintype.card K) - stability μ g β) := by rw [sum_variance_plugIn]
    _ = ∑ S : Finset ι, χ * ((β + (1 + β) / Fintype.card K) ^ #S - β ^ #S) * weight μ g S := by
        simp only [stability, ← sum_sub_distrib, mul_sum, mul_assoc, sub_mul]
    _ ≤ _ := sum_weight_le μ g _ (power_growth_le b_pos L_pos one_le hβ long)

/-- **The signal is large.** Neither the degrees above `L` nor the covers carry much of `Φ`. -/
theorem signal_ge {μ : Law (Sample n k)} {a : Tuple n k} {g : (ι → Sample n k) → ℝ}
    (tuples : μ.map Prod.fst = model.tuple n k) (large : 2 * k ^ 2 ≤ n) (b_pos : 0 < b) (L_pos : 0 < L)
    (rare : Fintype.card ι * L * closedBound k t n (2 * k * L) ≤ 1 / 64) (one_le : 1 ≤ χ) (hβ : β = 1 / (32 * χ * b))
    (vanishes : ∀ z, ¬GirthAbove t (L + 1) (withTarget a z) → g z = 0) :
    15 / 16 * stability μ g β - 1 / b ^ L / 16 * ((μ.iid ι).ex fun z => g z ^ 2) ≤
      ∑ S : Finset ι with #S ≤ L, β ^ #S * (μ.iid ι).ex fun z => ind (CoverFree t S a z) * component μ g S z ^ 2 := by
  have β_pos := beta_pos b_pos one_le hβ
  have at_covers := covers_are_light tuples large L_pos rare vanishes β_pos.le (by linarith [beta_le b_pos one_le hβ])
  have high_degrees := sum_weight_le (β := β) (u := 0) (v := 1 / b ^ L / 16) μ g (fun j => if j ≤ L then 0 else β ^ j)
    fun j => by
      rw [zero_mul, zero_add]
      split_ifs with low
      · positivity
      calc β ^ j ≤ (2 * β) ^ j := pow_le_pow_left₀ β_pos.le (by linarith) j
        _ ≤ χ * (2 * β) ^ j := le_mul_of_one_le_left (by positivity) one_le
        _ ≤ _ := high_power_le b_pos one_le hβ (not_le.1 low)
  have parts : stability μ g β =
      ∑ S : Finset ι with #S ≤ L, β ^ #S * ((μ.iid ι).ex fun z => ind (CoverFree t S a z) * component μ g S z ^ 2) +
      ∑ S : Finset ι with #S ≤ L, β ^ #S * ((μ.iid ι).ex fun z => ind (¬CoverFree t S a z) * component μ g S z ^ 2) +
      ∑ S : Finset ι, (if #S ≤ L then 0 else β ^ #S) * weight μ g S := by
    simp only [stability, sum_filter, ← sum_add_distrib, ind_not, sub_mul, one_mul, Law.ex_sub, EfronStein.weight]
    exact sum_congr rfl fun S _ => by split_ifs <;> ring
  linarith

end Estimator

/-! ## On average over the key and the target -/

/-- The edge is a lower bound on the weight at degree 0, by (5.6). -/
theorem IsPredictor.le_meanStability (hh : IsPredictor model P t b L h) (nonneg : 0 ≤ β) :
    1 / (b : ℝ) ^ L ≤ model.meanStability P h β := by
  refine hh.edge.trans ((Law.ex_sq_le _ _).trans (Law.ex_mono _ fun x => ?_))
  refine (Law.ex_sq_le _ _).trans (Law.ex_mono _ fun a => ?_)
  calc _ = excess P (x ∘ a) ^ 2 * ((model.sample P x).iid ι).ex (h a) ^ 2 := by rw [← mul_pow, ← Law.ex_const_mul]
    _ ≤ ((model.sample P x).iid ι).ex (h a) ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (abs_excess_le P _))
    _ = β ^ #(∅ : Finset ι) * weight (model.sample P x) (h a) ∅ := by simp [EfronStein.weight]
    _ ≤ stability (model.sample P x) (h a) β :=
        single_le_sum (f := fun S : Finset ι => β ^ #S * weight (model.sample P x) (h a) S)
          (fun S _ => mul_nonneg (pow_nonneg nonneg _) (EfronStein.weight_nonneg _ _ S)) (mem_univ ∅)

/-- **Proposition 5.7.** On the whole, the components of degree at most `L` stand far above the errors of their
estimators, at written samples that contain no cover. -/
theorem IsPredictor.components_measurable (hh : IsPredictor model P t b L h) (K : Type) [Fintype K] [Nonempty K]
    (large : 2 * k ^ 2 ≤ n) (b_pos : 0 < b) (L_pos : 0 < L)
    (rare : Fintype.card ι * L * closedBound k t n (2 * k * L) ≤ 1 / 64)
    (one_le : 1 ≤ χ) (hβ : β = 1 / (32 * χ * b)) (long : 2 ^ 11 * χ ^ 2 * b * L ≤ Fintype.card K) :
    3 / 4 * model.meanStability P h β ≤ ∑ S : Finset ι with #S ≤ L, β ^ #S * model.mean P fun x a z =>
      ind (CoverFree t S a z) * (component (model.sample P x) (h a) S z ^ 2 -
        χ * (lists (model.sample P x) ι K).variance (plugIn (h a) S z)) := by
  have β_pos := Estimator.beta_pos b_pos one_le hβ
  have χ_pos : 0 < χ := by positivity
  -- For each key and target, subtract the error from the signal.
  have margin {μ : Law (Sample n k)} (tuples : μ.map Prod.fst = model.tuple n k) (a : Tuple n k) :
      7 / 8 * stability μ (h a) β - 1 / b ^ L / 8 * ((μ.iid ι).ex fun z => h a z ^ 2) ≤
        ∑ S : Finset ι with #S ≤ L, β ^ #S * (μ.iid ι).ex fun z =>
          ind (CoverFree t S a z) * (component μ (h a) S z ^ 2 - χ * (lists μ ι K).variance (plugIn (h a) S z)) := by
    have signal := Estimator.signal_ge tuples large b_pos L_pos rare one_le hβ (hh.vanishes a)
    have error := Estimator.error_le μ (h a) b_pos L_pos one_le hβ long
    have fewer : ∑ S : Finset ι with #S ≤ L,
          β ^ #S * ((μ.iid ι).ex fun z => ind (CoverFree t S a z) * (lists μ ι K).variance (plugIn (h a) S z)) ≤
        ∑ S : Finset ι, β ^ #S * (μ.iid ι).ex fun z => (lists μ ι K).variance (plugIn (h a) S z) := by
      refine (sum_le_sum fun S _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ =>
        mul_nonneg (pow_nonneg β_pos.le _) (Law.ex_nonneg _ _ fun z => Law.variance_nonneg _ _))
      exact mul_le_mul_of_nonneg_left
        (Law.ex_mono _ fun z => mul_le_of_le_one_left (Law.variance_nonneg _ _) (ind_le_one _)) (pow_nonneg β_pos.le _)
    simp only [mul_sub, mul_left_comm _ χ, Law.ex_sub, Law.ex_const_mul, sum_sub_distrib, ← mul_sum]
    linarith [mul_le_mul_of_nonneg_left fewer χ_pos.le]
  -- On average `h` has norm at most 1, and its edge makes `Φ` at least `b ^ -L`.
  have edge := hh.le_meanStability β_pos.le
  have norm := mul_le_of_le_one_right (show 0 ≤ 1 / (b : ℝ) ^ L / 8 by positivity) hh.norm_le
  have average := (unif (Str n)).ex_mono fun x => (model.tuple n k).ex_mono (margin (model.sample_map_fst P x))
  simp only [Law.ex_sub, Law.ex_const_mul, Law.ex_sum] at average
  calc _ ≤ 7 / 8 * model.meanStability P h β - 1 / b ^ L / 8 * model.mean P fun _ a z => h a z ^ 2 := by linarith
    _ ≤ _ := average

end SparseSearchToDecision
