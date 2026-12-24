import Shared.Probability.Concentration.SubGaussian

/-! # Bernstein's inequality -/

noncomputable section

open Real

namespace Law

variable {α ι : Type*} {A : ι → Type*} {b v t : ℝ}

/-- The exponential moment of a variable that is at most `b` and has mean at most zero. -/
theorem ex_exp_le_bernstein {μ : Law α} {X : α → ℝ} {l : ℝ} (hb : 0 ≤ b) (h : ∀ a ∈ μ.support, X a ≤ b)
    (mean : μ.ex X ≤ 0) (hl : 0 ≤ l) (small : l * b < 3) :
    (μ.ex fun a => exp (l * X a)) ≤ exp ((μ.ex fun a => X a ^ 2) * (l ^ 2 / (2 * (1 - l * b / 3)))) := by
  have pos : 0 < 2 * (1 - l * b / 3) := by linarith
  have point {x : ℝ} (hx : x ≤ l * b) : exp x ≤ 1 + x + x ^ 2 / (2 * (1 - l * b / 3)) := by
    rcases le_total x 0 with sign | sign
    · linarith [exp_le_quadratic_of_nonpos sign,
        div_le_div_of_nonneg_left (sq_nonneg x) pos (show _ ≤ 2 by linarith [mul_nonneg hl hb])]
    · exact (exp_le_one_add_add_sq_div sign (hx.trans_lt small)).trans
        (add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg x) pos (by linarith)))
  refine (μ.ex_mono_support (ψ := fun a => 1 + l * X a + X a ^ 2 * (l ^ 2 / (2 * (1 - l * b / 3)))) fun a ha =>
    (point (mul_le_mul_of_nonneg_left (h a ha) hl)).trans_eq (by rw [mul_pow, mul_comm (l ^ 2), mul_div_assoc])).trans
    (le_trans ?_ (add_one_le_exp _))
  rw [ex_add, ex_add, ex_const, ex_const_mul, ex_mul_const]
  linarith [mul_nonpos_of_nonneg_of_nonpos hl mean]

/-- The best exponent in Bernstein's method. -/
theorem exists_bernstein_parameter (hb : 0 ≤ b) (hv : 0 < v) (ht : 0 ≤ t) :
    ∃ l, 0 ≤ l ∧ l * b < 3 ∧ l * t - v * (l ^ 2 / (2 * (1 - l * b / 3))) = t ^ 2 / (2 * (v + b * t / 3)) := by
  obtain ⟨d, hd⟩ : ∃ d, d = v + b * t / 3 := ⟨_, rfl⟩
  have pos : 0 < d := by linarith [mul_nonneg hb ht]
  have e : 1 - t / d * b / 3 = v / d := by
    rw [show v = d - b * t / 3 by linarith, sub_div, div_self pos.ne']
    ring
  refine ⟨t / d, div_nonneg ht pos.le, by linarith [div_pos hv pos], ?_⟩
  rw [e, ← hd]
  field_simp
  ring

variable [Finite ι] (μ : ∀ i, Law (A i)) (S : Finset ι) (X : ∀ i, A i → ℝ)

/-- **Bernstein's inequality**, for independent terms that exceed their means by at most `b`. -/
theorem bernstein_upper (hb : 0 ≤ b) (h : ∀ i ∈ S, ∀ a ∈ (μ i).support, X i a - (μ i).ex (X i) ≤ b)
    (var : ∑ i ∈ S, (μ i).variance (X i) ≤ v) (hv : 0 < v) (ht : 0 ≤ t) :
    ((pi μ).pr fun x => ∑ i ∈ S, (μ i).ex (X i) + t ≤ ∑ i ∈ S, X i (x i)) ≤ exp (-(t ^ 2 / (2 * (v + b * t / 3)))) := by
  obtain ⟨l, hl, small, e⟩ := exists_bernstein_parameter hb hv ht
  have moment := ex_pi_exp_sum_le (μ := μ) (X := fun i a => X i a - (μ i).ex (X i)) fun i hi =>
    ex_exp_le_bernstein hb (h i hi) (by rw [ex_sub, ex_const, sub_self]) hl small
  refine (pr_mono _ fun x hx => ?_).trans ((pr_ge_le_of_ex_exp_le hl moment t).trans (exp_le_exp.2 ?_))
  · rw [Finset.sum_sub_distrib]
    linarith
  · rw [← e, ← Finset.sum_mul, neg_sub]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right var (div_nonneg (sq_nonneg l) (by linarith))) _
theorem bernstein_lower (hb : 0 ≤ b) (h : ∀ i ∈ S, ∀ a ∈ (μ i).support, (μ i).ex (X i) - X i a ≤ b)
    (var : ∑ i ∈ S, (μ i).variance (X i) ≤ v) (hv : 0 < v) (ht : 0 ≤ t) :
    ((pi μ).pr fun x => ∑ i ∈ S, X i (x i) ≤ ∑ i ∈ S, (μ i).ex (X i) - t) ≤ exp (-(t ^ 2 / (2 * (v + b * t / 3)))) := by
  refine (pr_mono _ fun x hx => ?_).trans (bernstein_upper μ S (fun i a => -X i a) hb
    (by simpa only [ex_neg, neg_sub_neg] using h) (le_trans (Finset.sum_le_sum fun i _ => ?_) var) hv ht)
  · simp only [ex_neg, Finset.sum_neg_distrib]
    linarith
  · exact (ex_congr _ fun a => by rw [ex_neg]; ring).le
theorem bernstein_abs (hb : 0 ≤ b) (h : ∀ i ∈ S, ∀ a ∈ (μ i).support, |X i a - (μ i).ex (X i)| ≤ b)
    (var : ∑ i ∈ S, (μ i).variance (X i) ≤ v) (hv : 0 < v) (ht : 0 ≤ t) :
    ((pi μ).pr fun x => t ≤ |∑ i ∈ S, X i (x i) - ∑ i ∈ S, (μ i).ex (X i)|) ≤
      2 * exp (-(t ^ 2 / (2 * (v + b * t / 3)))) :=
  (pr_le_add _ fun a ha => (le_abs.1 ha).imp (fun h => by linarith) fun h => by linarith).trans
    ((add_le_add (bernstein_upper μ S X hb (fun i hi a ha => (abs_sub_le_iff.1 (h i hi a ha)).1) var hv ht)
      (bernstein_lower μ S X hb (fun i hi a ha => (abs_sub_le_iff.1 (h i hi a ha)).2) var hv ht)).trans_eq (two_mul _).symm)

end Law
