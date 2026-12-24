import Shared.Probability.Independence
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Concentration.Jensen

/-! # Higher moments: limited independence, maxima and Khintchine's inequality -/

noncomputable section

open Real Finset Function

namespace Law

variable {α ι : Type*} {A : ι → Type*} {μ : Law α} {X : α → ℝ} {v t : ℝ}

/-- Markov's inequality for an even moment. -/
theorem pr_abs_ge_le_moment (μ : Law α) (X : α → ℝ) (m : ℕ) (ht : 0 < t) :
    (μ.pr fun a => t ≤ |X a|) ≤ (μ.ex fun a => X a ^ (2 * m)) / t ^ (2 * m) :=
  (μ.pr_mono fun _ h => (pow_le_pow_left₀ ht.le h _).trans_eq ((even_two_mul m).pow_abs _)).trans
    (μ.pr_ge_le (fun _ => (even_two_mul m).pow_nonneg _) (pow_pos ht _))

/-- The moments of a sub-Gaussian variable. -/
theorem SubGaussian.moment_le (h : μ.SubGaussian X v) (hv : 0 < v) (m : ℕ) :
    (μ.ex fun a => (X a - μ.ex X) ^ (2 * m)) ≤ 2 * (2 * m * v / exp 1) ^ m := by
  rcases m.eq_zero_or_pos with rfl | pos
  · simp
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 pos
  obtain ⟨s, hs, sq⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = 2 * m * v := ⟨_, sqrt_pos.2 (by positivity), sq_sqrt (by positivity)⟩
  have point (x : ℝ) : x ^ (2 * m) ≤ (s / exp 1) ^ (2 * m) * (exp (2 * m / s * x) + exp (-(2 * m / s) * x)) := by
    have linear : |x| ≤ s / exp 1 * exp (|x| / s) := by
      rw [div_mul_eq_mul_div, mul_div_assoc, ← exp_sub, ← div_le_iff₀' hs]
      linarith [add_one_le_exp (|x| / s - 1)]
    rw [← (even_two_mul m).pow_abs]
    refine (pow_le_pow_left₀ (abs_nonneg x) linear _).trans ?_
    rw [mul_pow, ← exp_nat_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases abs_choice x with e | e
    · exact le_add_of_le_of_nonneg (congrArg exp (by rw [e]; push_cast; ring)).le (exp_pos _).le
    · exact le_add_of_nonneg_of_le (exp_pos _).le (congrArg exp (by rw [e]; push_cast; ring)).le
  have e : v * (2 * m / s) ^ 2 / 2 = m := by
    rw [div_pow, sq]
    field_simp
  refine (μ.ex_mono fun a => point _).trans ?_
  rw [ex_const_mul, ex_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add (h _) (h _)) (by positivity)).trans_eq ?_
  have pos := exp_pos 1
  rw [neg_sq, e, ← two_mul, mul_left_comm, pow_mul, show exp (m : ℝ) = exp 1 ^ m by rw [← exp_nat_mul, mul_one], ← mul_pow, ← sq]
  exact congrArg (2 * · ^ m) (by field_simp)

/-- The expected maximum of sub-Gaussian variables of mean at most zero; `best` picks an index for each outcome. -/
theorem ex_max_le_of_subGaussian [Fintype ι] {X : ι → α → ℝ} (h : ∀ i, μ.SubGaussian (X i) v) (mean : ∀ i, μ.ex (X i) ≤ 0)
    (hv : 0 < v) (two : 1 < Fintype.card ι) (best : α → ι) :
    (μ.ex fun a => X (best a) a) ≤ √(2 * v * log (Fintype.card ι)) := by
  have hN : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.2 two
  have pos : 0 < 2 * v * log (Fintype.card ι) := mul_pos (by positivity) (log_pos hN)
  obtain ⟨l, hl, e⟩ : ∃ l, 0 < l ∧ √(2 * v * log (Fintype.card ι)) = l * v :=
    ⟨_, div_pos (sqrt_pos.2 pos) hv, (div_mul_cancel₀ _ hv.ne').symm⟩
  have sq : 2 * log (Fintype.card ι) = l ^ 2 * v := mul_left_cancel₀ hv.ne' (by have := sq_sqrt pos.le; rw [e] at this; linarith)
  have key : exp (μ.ex fun a => l * X (best a) a) ≤ ∑ _i : ι, exp (v * l ^ 2 / 2) :=
    (μ.jensen_exp _).trans ((μ.ex_mono (ψ := fun a => ∑ i, exp (l * (X i a - μ.ex (X i)))) fun a => le_trans
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [mean (best a)]) hl.le))
      (single_le_sum (f := fun i => exp (l * (X i a - μ.ex (X i)))) (fun _ _ => (exp_pos _).le) (mem_univ (best a)))).trans
      ((ex_sum _ _ _).trans_le (sum_le_sum fun i _ => h i l)))
  rw [sum_const, card_univ, nsmul_eq_mul, ← exp_log (one_pos.trans hN), ← exp_add, exp_le_exp, ex_const_mul] at key
  exact e ▸ le_of_mul_le_mul_left (by linarith) hl

/-! ## Limited independence -/

/-- The moments of a sum, up to order `k`, depend only on the laws of `k` coordinates at a time. -/
theorem ex_sum_pow_eq_of_local {ν ν' : Law (∀ i, A i)} {k : ℕ}
    (h : ∀ T : Finset ι, #T ≤ k → ∀ g : (∀ i, A i) → ℝ, (∀ x y, (∀ i ∈ T, x i = y i) → g x = g y) → ν.ex g = ν'.ex g)
    (S : Finset ι) (φ : ∀ i, A i → ℝ) {j : ℕ} (hj : j ≤ k) :
    (ν.ex fun x => (∑ i ∈ S, φ i (x i)) ^ j) = ν'.ex fun x => (∑ i ∈ S, φ i (x i)) ^ j := by
  classical
  have expand (x : ∀ i, A i) : (∑ i ∈ S, φ i (x i)) ^ j =
      ∑ r ∈ Fintype.piFinset fun _ : Fin j => S, ∏ a, φ (r a) (x (r a)) := by
    rw [← prod_univ_sum (fun _ : Fin j => S) fun _ i => φ i (x i), prod_const, card_univ, Fintype.card_fin]
  simp only [expand, ex_sum]
  exact sum_congr rfl fun r _ => h (univ.image r) (card_image_le.trans (by simpa using hj)) _ fun x y e =>
    prod_congr rfl fun a ha => by rw [e _ (mem_image_of_mem r ha)]

/-- **The tail bound for `2m`-wise independent terms** in `[0, 1]`. -/
theorem KWiseUniform.tail [Finite ι] [Finite α] [Nonempty α] {ν : Law (ι → α)} {m : ℕ} (h : ν.KWiseUniform (2 * m))
    (S : Finset ι) (φ : ι → α → ℝ) (bound : ∀ i ∈ S, ∀ a, 0 ≤ φ i a ∧ φ i a ≤ 1) (ht : 0 < t) :
    (ν.pr fun x => t ≤ |∑ i ∈ S, φ i (x i) - ∑ i ∈ S, (unif α).ex (φ i)|) ≤ 2 * (m * #S / (2 * exp 1) / t ^ 2) ^ m := by
  have nonneg (n : ℕ) : 0 ≤ 2 * (m * n / (2 * exp 1) / t ^ 2) ^ m := by positivity
  rcases S.eq_empty_or_nonempty with rfl | ne
  · exact (ν.pr_eq_zero fun _ => by simpa using ht).trans_le (nonneg _)
  have sub := subGaussian_sum_of_bounded (fun _ : ι => unif α) S φ (l := fun _ => 0) (u := fun _ => 1) fun i hi a _ => bound i hi a
  simp only [sub_zero, one_pow, sum_const, nsmul_eq_mul, mul_one] at sub
  have moment := sub.moment_le (div_pos (Nat.cast_pos.2 (card_pos.2 ne)) (by norm_num)) m
  simp only [ex_pi_sum, ← sum_sub_distrib] at moment ⊢
  refine (ν.pr_abs_ge_le_moment _ m ht).trans ?_
  rw [ex_sum_pow_eq_of_local (ν' := unif (ι → α)) (fun T hT g hg => congrArg (·.ex fun x => x) (h.map_eq_law hT hg)) S
    (fun i a => φ i a - (unif α).ex (φ i)) le_rfl, unif_fun]
  refine (div_le_div_of_nonneg_right moment (by positivity)).trans_eq ?_
  rw [mul_div_assoc, pow_mul, ← div_pow, ← div_div]
  exact congrArg (fun x => 2 * (x / exp 1 / t ^ 2) ^ m) (by ring)

/-- If many events happen, then some `k` of them happen together. -/
theorem pr_le_card_le_choose_mul (μ : Law α) (S : Finset ι) (E : ι → α → Prop) [∀ i a, Decidable (E i a)] {k : ℕ} {c : ℝ}
    (h : ∀ T ⊆ S, #T = k → (μ.pr fun a => ∀ i ∈ T, E i a) ≤ c) :
    (μ.pr fun a => k ≤ #{i ∈ S | E i a}) ≤ (#S).choose k * c := by
  rw [← card_powersetCard]
  refine (μ.pr_mono fun a many => ?_).trans (μ.pr_exists_mem_le_card_mul _ fun T hT => (mem_powersetCard.1 hT).elim (h T))
  obtain ⟨T, sub, size⟩ := exists_subset_card_eq many
  exact ⟨T, mem_powersetCard.2 ⟨sub.trans (filter_subset _ _), size⟩, fun i hi => (mem_filter.1 (sub hi)).2⟩

/-! ## Sums of independent terms of mean zero -/

section Centered
variable [Finite ι] (μ : ∀ i, Law (A i)) (S : Finset ι) (X : ∀ i, A i → ℝ)

theorem ex_pi_sum_sq (zero : ∀ i ∈ S, (μ i).ex (X i) = 0) :
    ((pi μ).ex fun x => (∑ i ∈ S, X i (x i)) ^ 2) = ∑ i ∈ S, (μ i).ex fun a => X i a ^ 2 := by
  have := variance_pi_sum μ S X
  simp only [variance, ex_pi_sum, sum_eq_zero zero, sub_zero] at this
  exact this.trans (sum_congr rfl fun i hi => by simp only [zero i hi, sub_zero])
theorem ex_pi_sum_pow_four (zero : ∀ i ∈ S, (μ i).ex (X i) = 0) :
    ((pi μ).ex fun x => (∑ i ∈ S, X i (x i)) ^ 4) = 3 * (∑ i ∈ S, (μ i).ex fun a => X i a ^ 2) ^ 2 +
      ∑ i ∈ S, (((μ i).ex fun a => X i a ^ 4) - 3 * ((μ i).ex fun a => X i a ^ 2) ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [forall_mem_insert] at zero
    have split (x : ∀ i, A i) (a : A j) : ∑ i ∈ insert j S, X i (update x j a i) = X j a + ∑ i ∈ S, X i (x i) := by
      rw [sum_insert hj, update_self]
      exact congrArg _ (sum_congr rfl fun i hi => by rw [update_of_ne fun e : i = j => hj (e ▸ hi)])
    have expand (y s : ℝ) : (y + s) ^ 4 = y ^ 4 + 4 * (s * y ^ 3) + 6 * (s ^ 2 * y ^ 2) + 4 * (s ^ 3 * y) + s ^ 4 := by ring
    rw [ex_pi_update μ j]
    simp only [split, expand, ex_add, ex_const_mul, ex_mul_const, ex_const]
    rw [ih zero.2, ex_pi_sum_sq μ S X zero.2, ex_pi_sum, sum_eq_zero zero.2, zero.1, sum_insert hj, sum_insert hj]
    ring

end Centered

/-! ## Random signs

A random sign is any `s` with `s² = 1` and mean zero, such as `bitSign` of a uniform bit. -/

section Signs
variable [Finite ι] {s : α → ℝ} (sq : ∀ a, s a ^ 2 = 1) (zero : μ.ex s = 0) (S : Finset ι) (w : ι → ℝ)
include zero

theorem ex_signs : ((μ.iid ι).ex fun x => ∑ i ∈ S, w i * s (x i)) = 0 :=
  (ex_pi_sum _ S fun i a => w i * s a).trans (sum_eq_zero fun i _ => by rw [ex_const_mul, zero, mul_zero])

include sq

theorem subGaussian_signs : (μ.iid ι).SubGaussian (fun x => ∑ i ∈ S, w i * s (x i)) (∑ i ∈ S, w i ^ 2) :=
  SubGaussian.pi_sum (X := fun i a => w i * s a) fun i _ => by
    simpa using (subGaussian_of_abs_le (μ := μ) fun a _ => (sq_le_one_iff_abs_le_one _).1 (sq a).le).const_mul (w i)
theorem ex_signs_sq : ((μ.iid ι).ex fun x => (∑ i ∈ S, w i * s (x i)) ^ 2) = ∑ i ∈ S, w i ^ 2 := by
  simpa only [mul_pow, sq, mul_one, ex_const] using
    ex_pi_sum_sq (fun _ : ι => μ) S (fun i a => w i * s a) fun i _ => by rw [ex_const_mul, zero, mul_zero]
theorem ex_signs_pow_four_le : ((μ.iid ι).ex fun x => (∑ i ∈ S, w i * s (x i)) ^ 4) ≤ 3 * (∑ i ∈ S, w i ^ 2) ^ 2 := by
  have four (a : α) : s a ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, sq, one_pow]
  rw [ex_pi_sum_pow_four (fun _ : ι => μ) S (fun i a => w i * s a) fun i _ => by rw [ex_const_mul, zero, mul_zero]]
  simp only [mul_pow, sq, four, mul_one, ex_const]
  exact add_le_of_nonpos_right (sum_nonpos fun i _ => by linarith [sq_nonneg (w i ^ 2)])
/-- **Khintchine's inequality**, upper bound. -/
theorem khintchine_upper (hv : 0 < v) (h : ∑ i ∈ S, w i ^ 2 ≤ v) (m : ℕ) :
    ((μ.iid ι).ex fun x => (∑ i ∈ S, w i * s (x i)) ^ (2 * m)) ≤ 2 * (2 * m * v / exp 1) ^ m := by
  simpa only [ex_signs zero, sub_zero] using ((subGaussian_signs sq zero S w).mono h).moment_le hv m
/-- **Khintchine's inequality**, lower bound. -/
theorem khintchine_lower : √((∑ i ∈ S, w i ^ 2) / 3) ≤ (μ.iid ι).ex fun x => |∑ i ∈ S, w i * s (x i)| := by
  have nonneg := (μ.iid ι).ex_nonneg (fun x => |∑ i ∈ S, w i * s (x i)|) fun _ => abs_nonneg _
  refine (sqrt_le_sqrt ?_).trans_eq (sqrt_sq nonneg)
  have key := ((μ.iid ι).ex_sq_cube_le fun x => ∑ i ∈ S, w i * s (x i)).trans
    (mul_le_mul_of_nonneg_left (ex_signs_pow_four_le sq zero S w) (sq_nonneg _))
  rw [ex_signs_sq sq zero] at key
  rcases (sum_nonneg fun i (_ : i ∈ S) => sq_nonneg (w i)).eq_or_lt with h | h
  · rw [← h, zero_div]
    exact sq_nonneg _
  exact le_of_mul_le_mul_left (by linarith) (pow_pos h 2)

end Signs

end Law
