import Shared.Probability.Gaussian.Definitions
import Shared.Probability.Measure.Series

/-! # The Poisson law

Its generating function, moments, sums, thinning and tails. -/

noncomputable section

open Real Finset

/-- `poissonMass` is the mass function of Mathlib's Poisson measure. -/
theorem poissonMass_eq_poissonMeasure (r : NNReal) (k : ℕ) : poissonMass r k = (ProbabilityTheory.poissonMeasure r).real {k} :=
  (ProbabilityTheory.poissonMeasure_real_singleton r k).symm

variable {r s : ℝ}

theorem poissonMass_nonneg (hr : 0 ≤ r) (k : ℕ) : 0 ≤ poissonMass r k := by
  unfold poissonMass
  positivity

@[simp] theorem poissonMass_zero (r : ℝ) : poissonMass r 0 = exp (-r) := by simp [poissonMass]

theorem poissonMass_succ_mul (r : ℝ) (k : ℕ) : poissonMass r (k + 1) * (k + 1) = r * poissonMass r k := by
  have : (0 : ℝ) < k.factorial := Nat.cast_pos.2 k.factorial_pos
  simp only [poissonMass, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-- The generating function. -/
theorem hasSum_poissonMass_mul_pow (r z : ℝ) : HasSum (fun k => poissonMass r k * z ^ k) (exp (r * (z - 1))) :=
  (((hasSum_exp (r * z)).mul_left (exp (-r))).congr_fun fun k => by rw [poissonMass, mul_pow]; ring).congr_value
    (by rw [← exp_add]; exact congrArg exp (by ring))

theorem hasSum_poissonMass (r : ℝ) : HasSum (poissonMass r) 1 := by simpa using hasSum_poissonMass_mul_pow r 1

/-- The identity of Chen and Stein: `E[k g(k)] = r E[g(k + 1)]`. -/
theorem hasSum_poissonMass_mul_mul {g : ℕ → ℝ} {a : ℝ} (h : HasSum (fun k => poissonMass r k * g (k + 1)) a) :
    HasSum (fun k => poissonMass r k * (k * g k)) (r * a) := by
  simpa using HasSum.sum_range_add (f := fun k => poissonMass r k * (k * g k)) (k := 1)
    ((h.mul_left r).congr_fun fun k => by rw [Nat.cast_succ, ← mul_assoc, poissonMass_succ_mul, mul_assoc])

/-- The factorial moments. -/
theorem hasSum_poissonMass_mul_descFactorial (r : ℝ) (j : ℕ) : HasSum (fun k => poissonMass r k * k.descFactorial j) (r ^ j) := by
  induction j with
  | zero => simpa using hasSum_poissonMass r
  | succ j ih =>
    rw [pow_succ']
    refine (hasSum_poissonMass_mul_mul (g := fun k => (k - 1).descFactorial j) ih).congr_fun fun k => ?_
    cases k
    · simp
    · rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.add_sub_cancel]

/-- The mean. -/
theorem hasSum_poissonMass_mul_self (r : ℝ) : HasSum (fun k => poissonMass r k * k) r := by
  simpa using hasSum_poissonMass_mul_descFactorial r 1

/-- The variance. -/
theorem hasSum_poissonMass_mul_sq (r : ℝ) : HasSum (fun k => poissonMass r k * (k - r) ^ 2) r := by
  have mean := hasSum_poissonMass_mul_self r
  have second := hasSum_poissonMass_mul_mul (r := r) (g := fun k => k)
    ((mean.add (hasSum_poissonMass r)).congr_fun fun k => by push_cast; ring)
  exact (((second.sub (mean.mul_left (2 * r))).add ((hasSum_poissonMass r).mul_left (r ^ 2))).congr_fun
    fun k => by ring).congr_value (by ring)

/-- The sum of two independent Poisson variables is Poisson. -/
theorem poissonMass_add (r s : ℝ) (n : ℕ) : poissonMass (r + s) n = ∑ k ∈ range (n + 1), poissonMass r k * poissonMass s (n - k) := by
  simp only [poissonMass, add_pow, mul_sum, sum_div, neg_add, exp_add]
  refine sum_congr rfl fun k hk => ?_
  have pos (m : ℕ) : (0 : ℝ) < m.factorial := Nat.cast_pos.2 m.factorial_pos
  have := pos n
  have := pos k
  have := pos (n - k)
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.1 hk))]
  field_simp

/-- Thinning: sorting a Poisson number of items by `p`-coins gives two independent Poisson numbers. -/
theorem poissonMass_thinning (r p : ℝ) (j k : ℕ) :
    poissonMass r (j + k) * ((j + k).choose j * p ^ j * (1 - p) ^ k) = poissonMass (r * p) j * poissonMass (r * (1 - p)) k := by
  have pos (m : ℕ) : (0 : ℝ) < m.factorial := Nat.cast_pos.2 m.factorial_pos
  have := pos j
  have := pos k
  have := pos (j + k)
  have e : exp (-r) = exp (-(r * p)) * exp (-(r * (1 - p))) := by rw [← exp_add]; exact congrArg exp (by ring)
  simp only [poissonMass, e, Nat.cast_choose ℝ (Nat.le_add_right j k), Nat.add_sub_cancel_left, mul_pow, pow_add]
  field_simp

/-- Chernoff's bound, for an event that lies beyond `t` as seen from the mean `r`. -/
theorem poissonMass_tail {t : ℝ} (hr : 0 < r) (ht : 0 < t) (E : ℕ → Prop) [DecidablePred E]
    (beyond : ∀ k, E k → r ≤ t ∧ t ≤ k ∨ k ≤ t ∧ t ≤ r) :
    ∑' k, (if E k then poissonMass r k else 0) ≤ exp (t - r - t * log (t / r)) := by
  have pos := div_pos ht hr
  refine (hasSum_le (fun k => ?_) ((hasSum_poissonMass r).summable.ite E).hasSum
    ((hasSum_poissonMass_mul_pow r (exp (log (t / r)))).mul_right (exp (-(t * log (t / r)))))).trans_eq ?_
  · have mass := poissonMass_nonneg hr.le k
    split_ifs with h
    · rw [mul_assoc, ← exp_nat_mul, ← exp_add, ← sub_eq_add_neg, ← sub_mul]
      refine le_mul_of_one_le_right mass (one_le_exp ((beyond k h).elim (fun h => ?_) fun h => ?_))
      · exact mul_nonneg (sub_nonneg.2 h.2) (log_nonneg ((one_le_div hr).2 h.1))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h.1) (log_nonpos pos.le ((div_le_one hr).2 h.2))
    · positivity
  · rw [exp_log pos, ← exp_add, mul_sub, mul_div_cancel₀ _ hr.ne', mul_one, ← sub_eq_add_neg]
