import Shared.Probability.Product

/-! # Variance, Chebyshev's inequality and the second moment method -/

noncomputable section

open Finset

namespace Law

variable {α β ι : Type*} {A : ι → Type*} {t : ℝ} (μ : Law α) (X Y : α → ℝ)

/-- The covariance of two real random variables. -/
def covariance : ℝ := μ.ex fun a => (X a - μ.ex X) * (Y a - μ.ex Y)

theorem covariance_eq : μ.covariance X Y = (μ.ex fun a => X a * Y a) - μ.ex X * μ.ex Y := by
  simp only [covariance, sub_mul, mul_sub, ex_sub, ex_const_mul, ex_mul_const, ex_const]
  ring
theorem covariance_self : μ.covariance X X = μ.variance X := by simp only [covariance, variance, sq]
theorem covariance_comm : μ.covariance X Y = μ.covariance Y X := μ.ex_congr fun _ => mul_comm _ _
theorem covariance_sq_le : μ.covariance X Y ^ 2 ≤ μ.variance X * μ.variance Y := μ.ex_mul_sq_le _ _
theorem variance_map (f : α → β) (Z : β → ℝ) : (μ.map f).variance Z = μ.variance fun a => Z (f a) := rfl
@[simp] theorem variance_const (c : ℝ) : (μ.variance fun _ => c) = 0 := by simp [variance]
theorem variance_add_const (c : ℝ) : (μ.variance fun a => X a + c) = μ.variance X := by
  simp only [variance, ex_add, ex_const, add_sub_add_right_eq_sub]
theorem variance_const_mul (c : ℝ) : (μ.variance fun a => c * X a) = c ^ 2 * μ.variance X := by
  simp only [variance, ex_const_mul, ← mul_sub, mul_pow]
theorem variance_div_const (c : ℝ) : (μ.variance fun a => X a / c) = μ.variance X / c ^ 2 := by
  simp only [variance, ex_div_const, ← sub_div, div_pow]
theorem variance_neg : (μ.variance fun a => -X a) = μ.variance X := by simpa using μ.variance_const_mul X (-1)
theorem variance_add : (μ.variance fun a => X a + Y a) = μ.variance X + 2 * μ.covariance X Y + μ.variance Y := by
  simp only [variance_eq, covariance_eq, add_sq, ex_add, mul_assoc, ex_const_mul]
  ring
theorem variance_le_ex_sq : μ.variance X ≤ μ.ex fun a => X a ^ 2 := (μ.variance_eq X).trans_le (sub_le_self _ (sq_nonneg _))
theorem ex_sub_const_sq (c : ℝ) : (μ.ex fun a => (X a - c) ^ 2) = μ.variance X + (μ.ex X - c) ^ 2 := by
  simp only [variance_eq, sub_sq, ex_add, ex_sub, ex_mul_const, ex_const_mul, ex_const]
  ring
theorem variance_le_ex_sub_sq (c : ℝ) : μ.variance X ≤ μ.ex fun a => (X a - c) ^ 2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (μ.ex_sub_const_sq X c).symm
/-- The variance, from two independent samples. -/
theorem ex_ex_sub_sq : (μ.ex fun a => μ.ex fun b => (X b - X a) ^ 2) = 2 * μ.variance X := by
  rw [μ.ex_congr fun a => μ.ex_sub_const_sq X (X a), ex_add, ex_const, two_mul]
  exact congrArg _ (μ.ex_congr fun a => by ring)
/-- The law of total variance. -/
theorem variance_bind (f : α → Law β) (Z : β → ℝ) :
    (μ.bind f).variance Z = (μ.ex fun a => (f a).variance Z) + μ.variance fun a => (f a).ex Z := by
  simp only [variance_eq, ex_bind, ex_sub]
  ring
theorem variance_le_of_bounded {l u : ℝ} (h : ∀ a ∈ μ.support, l ≤ X a ∧ X a ≤ u) : μ.variance X ≤ (u - l) ^ 2 / 4 :=
  (μ.variance_le_ex_sub_sq X ((l + u) / 2)).trans (μ.ex_le_const_support fun a ha => by
    linarith [mul_nonneg (sub_nonneg.2 (h a ha).1) (sub_nonneg.2 (h a ha).2)])
theorem variance_le_ex (h : ∀ a, 0 ≤ X a ∧ X a ≤ 1) : μ.variance X ≤ μ.ex X :=
  (μ.variance_le_ex_sq X).trans (μ.ex_mono fun a => (sq _).trans_le (mul_le_of_le_one_left (h a).1 (h a).2))
theorem variance_indicator (E : α → Prop) [DecidablePred E] :
    (μ.variance fun a => if E a then 1 else 0) = μ.pr E * (1 - μ.pr E) := by
  rw [variance_eq, μ.ex_congr (ψ := fun a => if E a then 1 else 0) fun a => by split_ifs <;> norm_num, ← pr_eq]
  ring

/-! ## Sums -/

theorem ex_sum_sq (S : Finset ι) (X : ι → α → ℝ) :
    (μ.ex fun a => (∑ i ∈ S, X i a) ^ 2) = ∑ i ∈ S, ∑ j ∈ S, μ.ex fun a => X i a * X j a := by
  simp only [sq, Finset.sum_mul_sum, ex_sum]
theorem variance_sum (S : Finset ι) (X : ι → α → ℝ) :
    (μ.variance fun a => ∑ i ∈ S, X i a) = ∑ i ∈ S, ∑ j ∈ S, μ.covariance (X i) (X j) := by
  simp only [variance, ex_sum, ← Finset.sum_sub_distrib, ex_sum_sq, covariance]
/-- For pairwise uncorrelated terms, the variances add. -/
theorem variance_sum_of_uncorrelated (S : Finset ι) (X : ι → α → ℝ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (μ.ex fun a => X i a * X j a) = μ.ex (X i) * μ.ex (X j)) :
    (μ.variance fun a => ∑ i ∈ S, X i a) = ∑ i ∈ S, μ.variance (X i) :=
  (μ.variance_sum S X).trans (Finset.sum_congr rfl fun i hi => (Finset.sum_eq_single_of_mem i hi fun j hj ne => by
    rw [covariance_eq, h i hi j hj ne.symm, sub_self]).trans (μ.covariance_self _))
/-- For negatively correlated terms, the variance is at most the sum of the variances. -/
theorem variance_sum_le (S : Finset ι) (X : ι → α → ℝ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (μ.ex fun a => X i a * X j a) ≤ μ.ex (X i) * μ.ex (X j)) :
    (μ.variance fun a => ∑ i ∈ S, X i a) ≤ ∑ i ∈ S, μ.variance (X i) := by
  classical
  refine (μ.variance_sum S X).trans_le (Finset.sum_le_sum fun i hi => ?_)
  rw [← Finset.add_sum_erase _ _ hi, covariance_self]
  refine add_le_of_nonpos_right (Finset.sum_nonpos fun j hj => ?_)
  rw [covariance_eq]
  exact sub_nonpos.2 (h i hi j (Finset.mem_erase.1 hj).2 (Finset.mem_erase.1 hj).1.symm)
/-- For functions of pairwise independent variables, the variances add. -/
theorem variance_sum_of_pairwise (S : Finset ι) {Z : ∀ i, α → A i} (φ : ∀ i, A i → ℝ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → μ.Indep (Z i) (Z j)) :
    (μ.variance fun a => ∑ i ∈ S, φ i (Z i a)) = ∑ i ∈ S, (μ.map (Z i)).variance (φ i) :=
  μ.variance_sum_of_uncorrelated S (fun i a => φ i (Z i a)) fun i hi j hj ne =>
    (congrArg (·.ex fun w => φ i w.1 * φ j w.2) (h i hi j hj ne)).trans (ex_prod_mul _ _ (φ i) (φ j))
theorem variance_pi_sum [Finite ι] (μ : ∀ i, Law (A i)) (S : Finset ι) (φ : ∀ i, A i → ℝ) :
    ((pi μ).variance fun x => ∑ i ∈ S, φ i (x i)) = ∑ i ∈ S, (μ i).variance (φ i) := by
  classical
  rw [variance_sum_of_uncorrelated _ S (fun i (x : ∀ i, A i) => φ i (x i)) fun i _ j _ ne => by
    simpa only [Finset.prod_pair ne, ex_pi_apply] using ex_pi_prod_finset μ {i, j} φ]
  exact Finset.sum_congr rfl fun i _ => congrArg (·.variance (φ i)) (pi_map_apply μ i)

/-! ## Tails -/

/-- **Chebyshev's inequality.** -/
theorem chebyshev (ht : 0 < t) : (μ.pr fun a => t ≤ |X a - μ.ex X|) ≤ μ.variance X / t ^ 2 :=
  (μ.pr_mono fun _ h => (pow_le_pow_left₀ ht.le h 2).trans_eq (sq_abs _)).trans
    (μ.pr_ge_le (fun _ => sq_nonneg _) (pow_pos ht 2))
theorem chebyshev_upper (ht : 0 < t) : (μ.pr fun a => μ.ex X + t ≤ X a) ≤ μ.variance X / t ^ 2 :=
  (μ.pr_mono fun a h => le_abs.2 (.inl (by linarith))).trans (μ.chebyshev X ht)
theorem chebyshev_lower (ht : 0 < t) : (μ.pr fun a => X a ≤ μ.ex X - t) ≤ μ.variance X / t ^ 2 :=
  (μ.pr_mono fun a h => le_abs.2 (.inr (by linarith))).trans (μ.chebyshev X ht)
/-- The mean of pairwise independent samples from `ν` is rarely far from the expectation. -/
theorem chebyshev_pairwise_mean [Fintype ι] [Nonempty ι] {Z : ι → α → β} {ν : Law β} (φ : β → ℝ)
    (each : ∀ i, μ.map (Z i) = ν) (h : ∀ i j, i ≠ j → μ.Indep (Z i) (Z j)) (ht : 0 < t) :
    (μ.pr fun a => t ≤ |(∑ i, φ (Z i a)) / Fintype.card ι - ν.ex φ|) ≤ ν.variance φ / (Fintype.card ι * t ^ 2) := by
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have mean (i : ι) : (μ.ex fun a => φ (Z i a)) = ν.ex φ := congrArg (·.ex φ) (each i)
  have := μ.chebyshev (fun a => (∑ i, φ (Z i a)) / Fintype.card ι) ht
  rw [variance_div_const, μ.variance_sum_of_pairwise univ (Z := Z) (fun _ => φ) fun i _ j _ => h i j] at this
  simp only [ex_div_const, ex_sum, mean, each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ pos.ne'] at this
  exact this.trans_eq (by rw [sq (Fintype.card ι : ℝ), mul_div_mul_left _ _ pos.ne', div_div])
/-- Cauchy–Schwarz on an event. -/
theorem ex_ite_sq_le (E : α → Prop) [DecidablePred E] :
    (μ.ex fun a => if E a then X a else 0) ^ 2 ≤ μ.pr E * μ.ex fun a => X a ^ 2 := by
  have h := μ.ex_mul_sq_le (fun a => if E a then 1 else 0) X
  rw [μ.ex_congr (φ := fun a => (if E a then 1 else 0) ^ 2) (ψ := fun a => if E a then 1 else 0) fun a => by
    split_ifs <;> norm_num, ← pr_eq] at h
  simpa only [ite_mul, one_mul, zero_mul] using h
/-- **The second moment method.** -/
theorem second_moment : μ.ex X ^ 2 / (μ.ex fun a => X a ^ 2) ≤ μ.pr fun a => X a ≠ 0 := by
  classical
  have h := μ.ex_ite_sq_le X fun a => X a ≠ 0
  rw [μ.ex_congr (ψ := X) fun a => by by_cases h : X a = 0 <;> simp [h]] at h
  exact div_le_of_le_mul₀ (μ.ex_nonneg _ fun _ => sq_nonneg _) (μ.pr_nonneg _) h
theorem pr_eq_zero_le_variance_div (h : μ.ex X ≠ 0) : (μ.pr fun a => X a = 0) ≤ μ.variance X / μ.ex X ^ 2 :=
  (μ.pr_mono fun a ha => by rw [ha, zero_sub, abs_neg]).trans ((μ.chebyshev X (abs_pos.2 h)).trans_eq (by rw [sq_abs]))
/-- **The Paley–Zygmund inequality.** -/
theorem paley_zygmund {θ : ℝ} (mean : 0 ≤ μ.ex X) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) ^ 2 * μ.ex X ^ 2 / (μ.ex fun a => X a ^ 2) ≤ μ.pr fun a => θ * μ.ex X < X a := by
  classical
  refine div_le_of_le_mul₀ (μ.ex_nonneg _ fun _ => sq_nonneg _) (μ.pr_nonneg _) (le_trans ?_ (μ.ex_ite_sq_le X _))
  rw [← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 h1) mean) ?_ 2
  calc (1 - θ) * μ.ex X = μ.ex fun a => X a - θ * μ.ex X := by rw [ex_sub, ex_const]; ring
    _ ≤ _ := μ.ex_mono fun a => by split_ifs with h; exacts [sub_le_self _ (mul_nonneg h0 mean), sub_nonpos.2 (not_lt.1 h)]
/-- **Cantelli's inequality**, the one-sided form of Chebyshev's. -/
theorem cantelli (ht : 0 < t) : (μ.pr fun a => μ.ex X + t ≤ X a) ≤ μ.variance X / (μ.variance X + t ^ 2) := by
  have hv := μ.variance_nonneg X
  have pos : 0 < (μ.variance X + t ^ 2) / t := by positivity
  have e : (μ.variance X + t ^ 2) / t = μ.variance X / t + t := by rw [add_div, sq, mul_div_cancel_left₀ _ ht.ne']
  refine (μ.pr_mono fun a h => pow_le_pow_left₀ pos.le (by linarith : _ ≤ X a - (μ.ex X - μ.variance X / t)) 2).trans
    ((μ.pr_ge_le (fun _ => sq_nonneg _) (pow_pos pos 2)).trans_eq ?_)
  rw [ex_sub_const_sq, sub_sub_cancel, div_eq_div_iff (pow_pos pos 2).ne' (by positivity)]
  field_simp
  ring

end Law
