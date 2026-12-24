import OneWayToHiding.Definitions.Walk
import Shared.Probability.Basic
import Shared.Probability.Measure.Series

/-! # The random number of steps

`timeAverage n` is the mean under the geometric distribution with mean n, whose second moment is 2n² + n. -/

noncomputable section
namespace OneWayToHiding
variable {n : ℕ} {f g p : ℕ → ℝ} {x y : ℝ} {α : Type*}

/-- The series `timeAverage n f` converges to `x`. -/
def HasTimeAverage (n : ℕ) (f : ℕ → ℝ) (x : ℝ) : Prop := HasSum (fun t : ℕ => 1 / (n + 1) * (n / (n + 1)) ^ t * f t) x

theorem damping_lt_one (n : ℕ) : (n / (n + 1) : ℝ) < 1 := (div_lt_one (by positivity)).2 (lt_add_one _)

theorem one_sub_damping (n : ℕ) : (1 - n / (n + 1) : ℝ) = 1 / (n + 1) := by field

open ProbabilityTheory in
/-- Before each step the walk stops with probability 1/(n + 1). -/
theorem timeAverage_eq_integral (n : ℕ) (f : ℕ → ℝ) :
    timeAverage n f = ∫ t, f t ∂geometricMeasure ⟨1 / (n + 1), unitInterval.div_mem zero_le_one (by positivity) (by simp)⟩ := by
  rw [integral_geometricMeasure (unitInterval.coe_ne_zero.1 (by positivity))]
  exact tsum_congr fun t => by simp only [← one_sub_damping n, sub_sub_cancel, smul_eq_mul, mul_comm (_ ^ t)]

theorem hasTimeAverage_const (n : ℕ) (c : ℝ) : HasTimeAverage n (fun _ => c) c :=
  (((hasSum_geometric_of_lt_one (by positivity) (damping_lt_one n)).mul_left _).mul_right c).congr_value (by
    rw [one_sub_damping]; field_simp)

theorem hasTimeAverage_of_le (n : ℕ) {c : ℝ} (nonneg : ∀ t, 0 ≤ f t) (le : ∀ t, f t ≤ c) :
    HasTimeAverage n f (timeAverage n f) :=
  (Summable.of_nonneg_of_le (fun t => mul_nonneg (by positivity) (nonneg t))
    (fun t => mul_le_mul_of_nonneg_left (le t) (by positivity)) (HasSum.summable (hasTimeAverage_const n c))).hasSum

theorem hasTimeAverage_sqrt (n : ℕ) {c : ℝ} (le : ∀ t, p t ≤ c) :
    HasTimeAverage n (fun t => √(p t)) (timeAverage n fun t => √(p t)) :=
  hasTimeAverage_of_le n (fun _ => Real.sqrt_nonneg _) fun t => Real.sqrt_le_sqrt (le t)

theorem timeAverage_nonneg (n : ℕ) (nonneg : ∀ t, 0 ≤ f t) : 0 ≤ timeAverage n f :=
  tsum_nonneg fun t => mul_nonneg (by positivity) (nonneg t)

namespace HasTimeAverage

theorem eq (h : HasTimeAverage n f x) : timeAverage n f = x := HasSum.tsum_eq h

theorem add (hf : HasTimeAverage n f x) (hg : HasTimeAverage n g y) : HasTimeAverage n (fun t => f t + g t) (x + y) :=
  (HasSum.add hf hg).congr_fun fun _ => mul_add ..

theorem const_mul (hf : HasTimeAverage n f x) (c : ℝ) : HasTimeAverage n (fun t => c * f t) (c * x) :=
  (HasSum.mul_left c hf).congr_fun fun _ => mul_left_comm ..

theorem le (hf : HasTimeAverage n f x) (hg : HasTimeAverage n g y) (h : ∀ t, f t ≤ g t) : x ≤ y :=
  hasSum_le (fun t => mul_le_mul_of_nonneg_left (h t) (by positivity)) hf hg

theorem ex (μ : Law α) {f : α → ℕ → ℝ} {x : α → ℝ} (h : ∀ s, HasTimeAverage n (f s) (x s)) :
    HasTimeAverage n (fun t => μ.ex (f · t)) (μ.ex x) := by
  simp only [HasTimeAverage, Law.ex_eq_sum_support, Finset.mul_sum]
  exact hasSum_sum fun s _ => (h s).const_mul (μ.mass s)

end HasTimeAverage

/-! ## Moments -/

theorem norm_damping_lt_one (n : ℕ) : ‖(n / (n + 1) : ℝ)‖ < 1 := (Real.norm_of_nonneg (by positivity)).trans_lt (damping_lt_one n)

/-- The walk makes n steps on average. -/
theorem hasTimeAverage_steps (n : ℕ) : HasTimeAverage n (fun t => t) n :=
  (((hasSum_coe_mul_geometric_of_norm_lt_one (norm_damping_lt_one n)).mul_left (1 / (n + 1) : ℝ)).congr_fun fun t => by
    ring).congr_value (by rw [one_sub_damping]; field)

theorem hasTimeAverage_sq (n : ℕ) : HasTimeAverage n (fun t => t ^ 2) (2 * n ^ 2 + n) := by
  have pairs := (hasSum_choose_mul_geometric_of_norm_lt_one 2 (norm_damping_lt_one n)).mul_left (2 / (n + 1) : ℝ)
  refine ((pairs.sub (((hasTimeAverage_steps n).const_mul 3).add (hasTimeAverage_const n 2))).congr_fun fun t => ?_).congr_value ?_
  · rw [Nat.cast_choose_two]; push_cast; ring
  · simp only [one_sub_damping, Nat.reduceAdd]; field

/-- **A strict time bound** (Section 5). Giving up after k (n + 1) steps lowers the probability of success by at most e^(-k). -/
theorem timeAverage_le_truncated (n k : ℕ) (nonneg : ∀ t, 0 ≤ p t) (le_one : ∀ t, p t ≤ 1) :
    timeAverage n p ≤ (timeAverage n fun t => if t < k * (n + 1) then p t else 0) + Real.exp (-k) := by
  have tail (N : ℕ) : HasTimeAverage n (fun t => if t < N then 0 else 1) ((n / (n + 1)) ^ N) := by
    refine (HasSum.sum_range_add (k := N)
      (HasSum.congr_fun (hasTimeAverage_const n ((n / (n + 1)) ^ N)) fun t => ?_)).congr_value ?_
    · simp only [show ¬t + N < N by omega, ite_false, pow_add]; ring
    · rw [Finset.sum_eq_zero fun t ht => by simp [Finset.mem_range.1 ht], zero_add]
  have early := hasTimeAverage_of_le (f := fun t => if t < k * (n + 1) then p t else 0) (c := 1) n
    (fun t => by split_ifs <;> simp [nonneg]) fun t => by split_ifs <;> simp [le_one]
  refine ((hasTimeAverage_of_le n nonneg le_one).le (early.add (tail (k * (n + 1)))) fun t => ?_).trans (add_le_add le_rfl ?_)
  · split_ifs <;> simp [le_one]
  · calc (n / (n + 1) : ℝ) ^ (k * (n + 1)) = ((1 - 1 / (n + 1 : ℕ)) ^ (n + 1)) ^ k := by
          rw [pow_mul', Nat.cast_succ, ← one_sub_damping, sub_sub_cancel]
      _ ≤ Real.exp (-1) ^ k := pow_le_pow_left₀ (by push_cast; bound) (Real.one_sub_div_pow_le_exp_neg (by simp)) k
      _ = Real.exp (-k) := by rw [← Real.exp_nat_mul, mul_neg_one]

/-! ## Averaging amplitudes -/

/-- The square of the mean amplitude √(p t). This is what the walk's advantage is compared with. -/
def amplitudeAverage (n : ℕ) (p : ℕ → ℝ) : ℝ := timeAverage n (fun t => √(p t)) ^ 2

theorem amplitudeAverage_mono (n : ℕ) (h : ∀ t, f t ≤ p t) (le_one : ∀ t, p t ≤ 1) : amplitudeAverage n f ≤ amplitudeAverage n p :=
  pow_le_pow_left₀ (timeAverage_nonneg n fun _ => Real.sqrt_nonneg _)
    ((hasTimeAverage_sqrt n fun t => (h t).trans (le_one t)).le (hasTimeAverage_sqrt n le_one) fun t => Real.sqrt_le_sqrt (h t)) 2

/-- An average of vectors is no longer than the average of their lengths. -/
theorem norm_le_amplitudeAverage {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {z : ℕ → V} {Z : V}
    (length : ∀ t, p t = ‖z t‖ ^ 2) (le_one : ∀ t, p t ≤ 1) (sum : HasSum (fun t => (n / (n + 1) : ℝ) ^ t • z t) Z) :
    (1 / (n + 1)) ^ 2 * ‖Z‖ ^ 2 ≤ amplitudeAverage n p := by
  rw [← mul_pow, ← norm_smul_of_nonneg (by positivity)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((sum.const_smul _).norm_le_of_bounded (hasTimeAverage_sqrt n le_one) fun t => ?_) 2
  rw [smul_smul, norm_smul_of_nonneg (by positivity)]
  simp only [length, Real.sqrt_sq (norm_nonneg _), le_rfl]

/-- Jensen's inequality. -/
theorem amplitudeAverage_le (n : ℕ) (nonneg : ∀ t, 0 ≤ p t) (le_one : ∀ t, p t ≤ 1) : amplitudeAverage n p ≤ timeAverage n p := by
  have root := hasTimeAverage_sqrt n le_one
  rw [amplitudeAverage]
  generalize timeAverage n (fun t => √(p t)) = m at root ⊢
  have := (root.const_mul (2 * m)).le ((hasTimeAverage_of_le n nonneg le_one).add (hasTimeAverage_const n (m ^ 2))) fun t => by
    linarith [sq_nonneg (√(p t) - m), Real.sq_sqrt (nonneg t)]
  linarith

/-- Minkowski's inequality. -/
theorem ex_amplitudeAverage_le (n : ℕ) (μ : Law α) {p : α → ℕ → ℝ} (nonneg : ∀ s t, 0 ≤ p s t) (le_one : ∀ s t, p s t ≤ 1) :
    (μ.ex fun s => amplitudeAverage n (p s)) ≤ amplitudeAverage n fun t => μ.ex (p · t) := by
  have pos : 0 ≤ μ.ex fun s => amplitudeAverage n (p s) := μ.ex_nonneg _ fun _ => sq_nonneg _
  have := (HasTimeAverage.ex μ fun s => (hasTimeAverage_sqrt n (le_one s)).const_mul (timeAverage n fun t => √(p s t))).le
    ((hasTimeAverage_sqrt n fun t => μ.ex_le_const (le_one · t)).const_mul √(μ.ex fun s => amplitudeAverage n (p s))) fun t => by
      rw [← Real.sqrt_mul pos]
      refine Real.le_sqrt_of_sq_le ((μ.ex_mul_sq_le _ _).trans_eq ?_)
      simp only [Real.sq_sqrt (nonneg _ _), amplitudeAverage]
  have square := Real.sq_sqrt pos
  simp only [amplitudeAverage, ← pow_two] at this square ⊢
  linarith [sq_nonneg (√(μ.ex fun s => timeAverage n (fun t => √(p s t)) ^ 2) - timeAverage n fun t => √(μ.ex (p · t)))]

/-! ## The loss -/

/-- To bound the loss we may fix the random variables. -/
theorem lossAtMost_ex (μ : Law α) {L : ℝ} {Δ : α → ℝ} {p : α → ℕ → ℝ} (hL : 0 ≤ L) (nonneg : ∀ s t, 0 ≤ p s t)
    (le_one : ∀ s t, p s t ≤ 1) (h : ∀ s, Δ s ≤ L * amplitudeAverage n (p s)) :
    LossAtMost L n (μ.ex Δ) fun t => μ.ex (p · t) :=
  have sharp : μ.ex Δ ≤ L * amplitudeAverage n fun t => μ.ex (p · t) :=
    ((μ.ex_mono h).trans_eq (μ.ex_const_mul ..)).trans (mul_le_mul_of_nonneg_left (ex_amplitudeAverage_le n μ nonneg le_one) hL)
  ⟨sharp.trans (mul_le_mul_of_nonneg_left
    (amplitudeAverage_le n (fun t => μ.ex_nonneg _ (nonneg · t)) fun t => μ.ex_le_const (le_one · t)) hL), sharp⟩

theorem LossAtMost.mono {L Δ : ℝ} (h : LossAtMost L n Δ f) (hL : 0 ≤ L) (le : ∀ t, f t ≤ p t) (nonneg : ∀ t, 0 ≤ p t)
    (le_one : ∀ t, p t ≤ 1) : LossAtMost L n Δ p :=
  have sharp := h.2.trans (mul_le_mul_of_nonneg_left (amplitudeAverage_mono n le le_one) hL)
  ⟨sharp.trans (mul_le_mul_of_nonneg_left (amplitudeAverage_le n nonneg le_one) hL), sharp⟩

/-- **If extracting is as hard as a quantum search,** then so is distinguishing. -/
theorem LossAtMost.of_search {L Δ α β : ℝ} (h : LossAtMost L n Δ p) (hL : 0 ≤ L) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hard : ∀ t, p t ≤ (α + β * t) ^ 2) : Δ ≤ L * (α + β * n) ^ 2 := by
  have line := (hasTimeAverage_const n α).add ((hasTimeAverage_steps n).const_mul β)
  have le (t : ℕ) : √(p t) ≤ α + β * t := Real.sqrt_le_iff.2 ⟨by positivity, hard t⟩
  have root : HasTimeAverage n (fun t => √(p t)) (timeAverage n fun t => √(p t)) :=
    (Summable.of_nonneg_of_le (fun t => by positivity) (fun t => mul_le_mul_of_nonneg_left (le t) (by positivity))
      (HasSum.summable line)).hasSum
  exact h.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (timeAverage_nonneg n fun _ => Real.sqrt_nonneg _) (root.le line le) 2) hL)

end OneWayToHiding
