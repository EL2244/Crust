import Shared.Probability.Concentration.SubGaussian
import Shared.Probability.Entropy.Definitions

/-!
# Chernoff bounds

A sum of independent terms in `[0, 1]` is `SubPoisson`, and the multiplicative bounds follow from that alone. In the
upper tails `M` is any upper bound on the mean, and in the lower tails it is any lower bound.
-/

noncomputable section

open Real Finset

namespace Law

variable {α ι : Type*} {A : ι → Type*} {m M δ t p q : ℝ}

/-- The exponential moments of `X` are at most those of a Poisson variable of mean `m`. Both signs of the
exponent are included, so `m` is exactly the mean of `X`. -/
def SubPoisson (μ : Law α) (X : α → ℝ) (m : ℝ) : Prop := ∀ l : ℝ, (μ.ex fun a => exp (l * X a)) ≤ exp (m * (exp l - 1))

/-- A sum of independent terms in `[0, 1]`. -/
theorem subPoisson_sum [Finite ι] (μ : ∀ i, Law (A i)) (S : Finset ι) (X : ∀ i, A i → ℝ)
    (h : ∀ i ∈ S, ∀ a ∈ (μ i).support, 0 ≤ X i a ∧ X i a ≤ 1) :
    (pi μ).SubPoisson (fun x => ∑ i ∈ S, X i (x i)) (∑ i ∈ S, (μ i).ex (X i)) := fun l => by
  rw [Finset.sum_mul]
  exact ex_pi_exp_sum_le fun i hi => (ex_exp_le_coin (h i hi) l).trans (le_trans (by linarith) (add_one_le_exp _))
/-- The number of independent events that happen. -/
theorem subPoisson_count [Finite ι] (μ : ∀ i, Law (A i)) (S : Finset ι) (E : ∀ i, A i → Prop) [∀ i a, Decidable (E i a)] :
    (pi μ).SubPoisson (fun x => #{i ∈ S | E i (x i)}) (∑ i ∈ S, (μ i).pr (E i)) := by
  simpa only [← pr_eq, Finset.sum_boole] using
    subPoisson_sum μ S (fun i a => if E i a then 1 else 0) fun i _ a _ => by split_ifs <;> norm_num
/-- The number of samples that satisfy `E`. -/
theorem subPoisson_count_iid [Finite ι] (μ : Law α) (S : Finset ι) (E : α → Prop) [DecidablePred E] :
    (μ.iid ι).SubPoisson (fun x => #{i ∈ S | E (x i)}) (#S * μ.pr E) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using subPoisson_count (fun _ : ι => μ) S fun _ => E
theorem subPoisson_sum_of_indep [Finite ι] {μ : Law α} (S : Finset ι) {X : ι → α → ℝ} (indep : μ.MutuallyIndep X)
    (h : ∀ i ∈ S, ∀ a ∈ μ.support, 0 ≤ X i a ∧ X i a ≤ 1) :
    μ.SubPoisson (fun a => ∑ i ∈ S, X i a) (∑ i ∈ S, μ.ex (X i)) := by
  have := subPoisson_sum (fun i => μ.map (X i)) S (fun _ x => x) fun i hi x hx => by
    obtain ⟨a, ha, rfl⟩ := mem_support_map.1 hx
    exact h i hi a ha
  rwa [← show (μ.map fun a i => X i a) = _ from indep] at this

namespace SubPoisson

variable {μ : Law α} {X : α → ℝ}

/-- The upper tail, with a free parameter `z`. -/
theorem upper_of_one_le (h : μ.SubPoisson X m) (hM : m ≤ M) {z : ℝ} (hz : 1 ≤ z) (t : ℝ) :
    (μ.pr fun a => t ≤ X a) ≤ exp (M * (z - 1) - log z * t) :=
  pr_ge_le_of_ex_exp_le (log_nonneg hz) ((h _).trans (by
    rw [exp_log (by linarith)]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_right hM (sub_nonneg.2 hz)))) t
/-- **The Chernoff bound** `(e^δ / (1 + δ)^(1 + δ))^M`. -/
theorem upper_sharp (h : μ.SubPoisson X m) (hM : m ≤ M) (hδ : 0 ≤ δ) :
    (μ.pr fun a => (1 + δ) * M ≤ X a) ≤ exp (M * (δ - (1 + δ) * log (1 + δ))) :=
  (h.upper_of_one_le hM (le_add_of_nonneg_right hδ) _).trans_eq (congrArg exp (by ring))
theorem upper (h : μ.SubPoisson X m) (hM : m ≤ M) (h0 : 0 ≤ M) (hδ : 0 ≤ δ) :
    (μ.pr fun a => (1 + δ) * M ≤ X a) ≤ exp (-(δ ^ 2 * M / (2 + δ))) := by
  refine (h.upper_sharp hM hδ).trans (exp_le_exp.2 ?_)
  calc M * (δ - (1 + δ) * log (1 + δ)) ≤ M * (δ - (1 + δ) * (2 * δ / (δ + 2))) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_log_one_add_of_nonneg hδ)
          (by linarith)) _) h0
    _ = _ := by
        field_simp
        ring
theorem upper_of_le_one (h : μ.SubPoisson X m) (hM : m ≤ M) (h0 : 0 ≤ M) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (μ.pr fun a => (1 + δ) * M ≤ X a) ≤ exp (-(δ ^ 2 * M / 3)) :=
  (h.upper hM h0 hδ).trans (exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith))))
theorem twice (h : μ.SubPoisson X m) (hM : m ≤ M) (h0 : 0 ≤ M) : (μ.pr fun a => 2 * M ≤ X a) ≤ exp (-(M / 3)) := by
  simpa only [one_add_one_eq_two, one_pow, one_mul] using h.upper_of_le_one hM h0 zero_le_one le_rfl
theorem six_times (h : μ.SubPoisson X m) (ht : 6 * m ≤ t) (h0 : 0 ≤ t) : (μ.pr fun a => t ≤ X a) ≤ 2 ^ (-t) := by
  refine (h.upper_of_one_le le_rfl (z := 2 ^ 2) (by norm_num) t).trans ?_
  have half : 1 / 2 ≤ log 2 := le_trans (by norm_num) (one_sub_inv_le_log_of_pos two_pos)
  rw [rpow_def_of_pos two_pos, log_pow, exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_right half h0]
/-- Far above the mean. -/
theorem upper_rpow (h : μ.SubPoisson X m) (hM : m ≤ M) (h0 : 0 < M) (ht : 0 < t) :
    (μ.pr fun a => t ≤ X a) ≤ (exp 1 * M / t) ^ t := by
  rcases le_total t M with le | le
  · exact (μ.pr_le_one _).trans (one_le_rpow ((one_le_div ht).2
      (le.trans (le_mul_of_one_le_left h0.le (one_le_exp zero_le_one)))) ht.le)
  refine (h.upper_of_one_le hM ((one_le_div h0).2 le) t).trans ?_
  rw [rpow_def_of_pos (by positivity), exp_le_exp, log_div ht.ne' h0.ne', log_div (by positivity) ht.ne',
    log_mul (exp_pos 1).ne' h0.ne', log_exp, mul_sub, mul_div_cancel₀ _ h0.ne']
  linarith
/-- **The Chernoff bound** for the lower tail. -/
theorem lower (h : μ.SubPoisson X m) (hM : M ≤ m) (h0 : 0 ≤ M) (hδ : 0 ≤ δ) :
    (μ.pr fun a => X a ≤ (1 - δ) * M) ≤ exp (-(δ ^ 2 * M / 2)) := by
  have hl := neg_nonpos.2 hδ
  refine (pr_le_le_of_ex_exp_le hl (h _) _).trans (exp_le_exp.2 ?_)
  linarith [mul_le_mul_of_nonneg_left (exp_le_quadratic_of_nonpos hl) h0,
    mul_nonneg (sub_nonneg.2 hM) (sub_nonneg.2 (exp_le_one_iff.2 hl))]
theorem half (h : μ.SubPoisson X m) (hM : M ≤ m) (h0 : 0 ≤ M) : (μ.pr fun a => X a ≤ M / 2) ≤ exp (-(M / 8)) :=
  ((μ.pr_mono fun a ha => by linarith).trans (h.lower hM h0 (δ := 1 / 2) (by norm_num))).trans_eq (congrArg exp (by ring))
/-- Both tails. -/
protected theorem abs (h : μ.SubPoisson X m) (h0 : 0 ≤ m) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (μ.pr fun a => δ * m ≤ |X a - m|) ≤ 2 * exp (-(δ ^ 2 * m / 3)) :=
  (μ.pr_le_add fun a ha => (le_abs.1 ha).imp (fun h => by linarith) fun h => by linarith).trans
    ((add_le_add (h.upper_of_le_one le_rfl h0 hδ hδ1) ((h.lower le_rfl h0 hδ).trans
      (exp_le_exp.2 (by linarith [mul_nonneg (sq_nonneg δ) h0])))).trans_eq (two_mul _).symm)

end SubPoisson

/-! ## The bounds by relative entropy -/

theorem one_sub_add_mul_exp_pos (h0 : 0 ≤ p) (h1 : p < 1) (l : ℝ) : 0 < 1 - p + p * exp l :=
  add_pos_of_pos_of_nonneg (sub_pos.2 h1) (mul_nonneg h0 (exp_pos l).le)

/-- The best exponent in Chernoff's method. -/
theorem exists_chernoff_parameter (p0 : 0 < p) (p1 : p < 1) (q0 : 0 < q) (q1 : q < 1) :
    ∃ l, (p ≤ q → 0 ≤ l) ∧ (q ≤ p → l ≤ 0) ∧ log (1 - p + p * exp l) = l * q - binaryKL q p := by
  have p1 := sub_pos.2 p1
  have q1 := sub_pos.2 q1
  refine ⟨log (q / p) - log ((1 - q) / (1 - p)), fun h => ?_, fun h => ?_, ?_⟩
  · linarith [log_nonneg ((one_le_div p0).2 h), log_nonpos (div_pos q1 p1).le ((div_le_one p1).2 (by linarith))]
  · linarith [log_nonpos (div_pos q0 p0).le ((div_le_one p0).2 h), log_nonneg ((one_le_div p1).2 (by linarith : _ ≤ 1 - q))]
  · rw [exp_sub, exp_log (div_pos q0 p0), exp_log (div_pos q1 p1),
      show 1 - p + p * (q / p / ((1 - q) / (1 - p))) = ((1 - q) / (1 - p))⁻¹ by field_simp; ring, log_inv, binaryKL]
    ring

variable [Finite ι] (μ : ∀ i, Law (A i)) (S : Finset ι) (X : ∀ i, A i → ℝ)

theorem ex_exp_sum_le_binomial (h : ∀ i ∈ S, ∀ a ∈ (μ i).support, 0 ≤ X i a ∧ X i a ≤ 1) (p0 : 0 ≤ p) (p1 : p < 1)
    {l : ℝ} (mean : (∑ i ∈ S, (μ i).ex (X i) - #S * p) * (exp l - 1) ≤ 0) :
    ((pi μ).ex fun x => exp (l * ∑ i ∈ S, X i (x i))) ≤ exp (#S * log (1 - p + p * exp l)) := by
  have pos := one_sub_add_mul_exp_pos p0 p1 l
  refine (ex_pi_exp_sum_le (c := fun i => log (1 - p + p * exp l) + ((μ i).ex (X i) - p) * (exp l - 1) /
    (1 - p + p * exp l)) fun i hi => (ex_exp_le_coin (h i hi) l).trans ?_).trans (exp_le_exp.2 ?_)
  · rw [exp_add, exp_log pos]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) pos.le)
    rw [mul_add, mul_div_cancel₀ _ pos.ne']
    linarith
  · simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg mean pos.le)

/-- **The Chernoff–Hoeffding bound**, upper tail. -/
theorem chernoff_kl_upper (h : ∀ i ∈ S, ∀ a ∈ (μ i).support, 0 ≤ X i a ∧ X i a ≤ 1)
    (mean : ∑ i ∈ S, (μ i).ex (X i) ≤ #S * p) (p0 : 0 < p) (pq : p ≤ q) (q1 : q < 1) :
    ((pi μ).pr fun x => #S * q ≤ ∑ i ∈ S, X i (x i)) ≤ exp (-(#S * binaryKL q p)) := by
  obtain ⟨l, hl, -, e⟩ := exists_chernoff_parameter p0 (pq.trans_lt q1) (p0.trans_le pq) q1
  exact (pr_ge_le_of_ex_exp_le (hl pq) (ex_exp_sum_le_binomial μ S X h p0.le (pq.trans_lt q1)
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 mean) (sub_nonneg.2 (one_le_exp (hl pq))))) _).trans_eq
    (congrArg exp (by rw [e]; ring))
/-- **The Chernoff–Hoeffding bound**, lower tail. -/
theorem chernoff_kl_lower (h : ∀ i ∈ S, ∀ a ∈ (μ i).support, 0 ≤ X i a ∧ X i a ≤ 1)
    (mean : #S * p ≤ ∑ i ∈ S, (μ i).ex (X i)) (q0 : 0 < q) (qp : q ≤ p) (p1 : p < 1) :
    ((pi μ).pr fun x => ∑ i ∈ S, X i (x i) ≤ #S * q) ≤ exp (-(#S * binaryKL q p)) := by
  obtain ⟨l, -, hl, e⟩ := exists_chernoff_parameter (q0.trans_le qp) p1 q0 (qp.trans_lt p1)
  exact (pr_le_le_of_ex_exp_le (hl qp) (ex_exp_sum_le_binomial μ S X h (q0.le.trans qp) p1
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 mean) (sub_nonpos.2 (exp_le_one_iff.2 (hl qp))))) _).trans_eq
    (congrArg exp (by rw [e]; ring))

end Law
