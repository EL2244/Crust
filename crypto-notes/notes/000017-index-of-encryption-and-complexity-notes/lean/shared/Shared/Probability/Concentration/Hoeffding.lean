import Shared.Probability.Concentration.SubGaussian
import Shared.Probability.Uniform

/-!
# Hoeffding's inequality

The samples are drawn from `Law.pi μ` or `μ.iid ι`. For uniform coins, rewrite with `unif_pi` or `unif_fun` first.
-/

noncomputable section

open Real Finset

namespace Law

variable {α ι : Type*} {A : ι → Type*} {t ε p : ℝ}

/-! ## Sums of independent bounded terms -/

section Sums
variable [Finite ι] (μ : ∀ i, Law (A i)) (S : Finset ι) (X : ∀ i, A i → ℝ) {l u : ι → ℝ}

theorem subGaussian_sum_of_bounded (h : ∀ i ∈ S, ∀ a ∈ (μ i).support, l i ≤ X i a ∧ X i a ≤ u i) :
    (pi μ).SubGaussian (fun x => ∑ i ∈ S, X i (x i)) ((∑ i ∈ S, (u i - l i) ^ 2) / 4) := by
  rw [Finset.sum_div]
  exact .pi_sum fun i hi => subGaussian_of_bounded (h i hi)

theorem hoeffding_exponent (t c : ℝ) : t ^ 2 / (2 * (c / 4)) = 2 * t ^ 2 / c := by
  rw [show 2 * (c / 4) = c / 2 by ring, div_div_eq_mul_div, mul_comm]

/-- **Hoeffding's inequality**, upper tail. -/
theorem hoeffding_upper (h : ∀ i ∈ S, ∀ a ∈ (μ i).support, l i ≤ X i a ∧ X i a ≤ u i) (ht : 0 ≤ t) :
    ((pi μ).pr fun x => ∑ i ∈ S, (μ i).ex (X i) + t ≤ ∑ i ∈ S, X i (x i)) ≤
      exp (-(2 * t ^ 2 / ∑ i ∈ S, (u i - l i) ^ 2)) := by
  simpa only [ex_pi_sum, hoeffding_exponent] using (subGaussian_sum_of_bounded μ S X h).upper ht
/-- **Hoeffding's inequality**, lower tail. -/
theorem hoeffding_lower (h : ∀ i ∈ S, ∀ a ∈ (μ i).support, l i ≤ X i a ∧ X i a ≤ u i) (ht : 0 ≤ t) :
    ((pi μ).pr fun x => ∑ i ∈ S, X i (x i) ≤ ∑ i ∈ S, (μ i).ex (X i) - t) ≤
      exp (-(2 * t ^ 2 / ∑ i ∈ S, (u i - l i) ^ 2)) := by
  simpa only [ex_pi_sum, hoeffding_exponent] using (subGaussian_sum_of_bounded μ S X h).lower ht
/-- **Hoeffding's inequality**, both tails. -/
theorem hoeffding_abs (h : ∀ i ∈ S, ∀ a ∈ (μ i).support, l i ≤ X i a ∧ X i a ≤ u i) (ht : 0 ≤ t) :
    ((pi μ).pr fun x => t ≤ |∑ i ∈ S, X i (x i) - ∑ i ∈ S, (μ i).ex (X i)|) ≤
      2 * exp (-(2 * t ^ 2 / ∑ i ∈ S, (u i - l i) ^ 2)) := by
  simpa only [ex_pi_sum, hoeffding_exponent] using (subGaussian_sum_of_bounded μ S X h).abs ht

/-- Terms of mean zero and size at most `c i`, such as random signs with weights. -/
theorem hoeffding_centered {c : ι → ℝ} {v : ℝ} (zero : ∀ i ∈ S, (μ i).ex (X i) = 0)
    (h : ∀ i ∈ S, ∀ a, |X i a| ≤ c i) (hv : ∑ i ∈ S, c i ^ 2 ≤ v) (ht : 0 ≤ t) :
    ((pi μ).pr fun x => t ≤ ∑ i ∈ S, X i (x i)) ≤ exp (-(t ^ 2 / (2 * v))) := by
  simpa only [ex_pi_sum, Finset.sum_eq_zero zero, zero_add] using
    ((SubGaussian.pi_sum (μ := μ) fun i hi => subGaussian_of_abs_le fun a _ => h i hi a).mono hv).upper ht
theorem hoeffding_centered_abs {c : ι → ℝ} {v : ℝ} (zero : ∀ i ∈ S, (μ i).ex (X i) = 0)
    (h : ∀ i ∈ S, ∀ a, |X i a| ≤ c i) (hv : ∑ i ∈ S, c i ^ 2 ≤ v) (ht : 0 ≤ t) :
    ((pi μ).pr fun x => t ≤ |∑ i ∈ S, X i (x i)|) ≤ 2 * exp (-(t ^ 2 / (2 * v))) := by
  simpa only [ex_pi_sum, Finset.sum_eq_zero zero, sub_zero] using
    ((SubGaussian.pi_sum (μ := μ) fun i hi => subGaussian_of_abs_le fun a _ => h i hi a).mono hv).abs ht

/-! ## Counting independent events -/

theorem hoeffding_exponent_mul (n ε c : ℝ) : 2 * (n * ε) ^ 2 / (n * c) = 2 * n * ε ^ 2 / c := by
  rcases eq_or_ne n 0 with rfl | h
  · simp
  · rw [← mul_div_mul_left (2 * n * ε ^ 2) c h]
    congr 1
    ring

variable (E : ∀ i, A i → Prop) [∀ i a, Decidable (E i a)]

/-- Of independent events of probability at most `p`, rarely does a fraction `p + ε` happen. -/
theorem hoeffding_count_upper (h : ∀ i ∈ S, (μ i).pr (E i) ≤ p) (hε : 0 ≤ ε) :
    ((pi μ).pr fun x => #S * (p + ε) ≤ #{i ∈ S | E i (x i)}) ≤ exp (-(2 * #S * ε ^ 2)) := by
  have := hoeffding_upper μ S (fun i a => if E i a then 1 else 0) (l := fun _ => 0) (u := fun _ => 1)
    (fun i _ a _ => by split_ifs <;> norm_num) (mul_nonneg (Nat.cast_nonneg #S) hε)
  simp only [← pr_eq, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, hoeffding_exponent_mul, sub_zero, one_pow,
    div_one] at this
  exact (pr_mono _ fun x hx => by linarith [(Finset.sum_le_card_nsmul _ _ p h).trans_eq (nsmul_eq_mul _ _)]).trans this
/-- Of independent events of probability at least `p`, rarely does only a fraction `p - ε` happen. -/
theorem hoeffding_count_lower (h : ∀ i ∈ S, p ≤ (μ i).pr (E i)) (hε : 0 ≤ ε) :
    ((pi μ).pr fun x => #{i ∈ S | E i (x i)} ≤ #S * (p - ε)) ≤ exp (-(2 * #S * ε ^ 2)) := by
  have := hoeffding_lower μ S (fun i a => if E i a then 1 else 0) (l := fun _ => 0) (u := fun _ => 1)
    (fun i _ a _ => by split_ifs <;> norm_num) (mul_nonneg (Nat.cast_nonneg #S) hε)
  simp only [← pr_eq, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, hoeffding_exponent_mul, sub_zero, one_pow,
    div_one] at this
  exact (pr_mono _ fun x hx => by linarith [(nsmul_eq_mul _ _).ge.trans (Finset.card_nsmul_le_sum _ _ p h)]).trans this

end Sums

variable [Fintype ι]

/-- **Majority vote.** If each trial succeeds with probability at least `1/2 + ε`, rarely do at most half succeed. -/
theorem hoeffding_majority (μ : ∀ i, Law (A i)) (E : ∀ i, A i → Prop) [∀ i a, Decidable (E i a)]
    (h : ∀ i, 1 / 2 + ε ≤ (μ i).pr (E i)) (hε : 0 ≤ ε) :
    ((pi μ).pr fun x => 2 * #{i | E i (x i)} ≤ Fintype.card ι) ≤ exp (-(2 * Fintype.card ι * ε ^ 2)) := by
  refine (pr_mono _ fun x hx => ?_).trans (hoeffding_count_lower μ univ E (fun i _ => h i) hε)
  have : (2 : ℝ) * #{i | E i (x i)} ≤ Fintype.card ι := by exact_mod_cast hx
  rw [Finset.card_univ]
  linarith

/-! ## The mean of a sample -/

variable (μ : Law α) (ι)

section Mean
variable (X : α → ℝ) {l u : ℝ}

theorem hoeffding_mean_upper (h : ∀ a, l ≤ X a ∧ X a ≤ u) (hε : 0 ≤ ε) :
    ((μ.iid ι).pr fun x => μ.ex X + ε ≤ (∑ i, X (x i)) / Fintype.card ι) ≤
      exp (-(2 * Fintype.card ι * ε ^ 2 / (u - l) ^ 2)) := by
  have := hoeffding_upper (fun _ : ι => μ) univ (fun _ => X) (l := fun _ => l) (u := fun _ => u) (fun _ _ a _ => h a)
    (mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hε)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hoeffding_exponent_mul] at this
  refine (pr_mono _ fun x hx => ?_).trans this
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · linarith [(le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos)).1 hx]
theorem hoeffding_mean_lower (h : ∀ a, l ≤ X a ∧ X a ≤ u) (hε : 0 ≤ ε) :
    ((μ.iid ι).pr fun x => (∑ i, X (x i)) / Fintype.card ι ≤ μ.ex X - ε) ≤
      exp (-(2 * Fintype.card ι * ε ^ 2 / (u - l) ^ 2)) := by
  have := hoeffding_mean_upper ι μ (fun a => -X a) (fun a => ⟨neg_le_neg (h a).2, neg_le_neg (h a).1⟩) hε
  simp only [neg_sub_neg, ex_neg, Finset.sum_neg_distrib, neg_div] at this
  exact (pr_mono _ fun x hx => by linarith).trans this
/-- The mean of a sample is rarely far from the expectation. -/
theorem hoeffding_mean (h : ∀ a, l ≤ X a ∧ X a ≤ u) (hε : 0 ≤ ε) :
    ((μ.iid ι).pr fun x => ε ≤ |(∑ i, X (x i)) / Fintype.card ι - μ.ex X|) ≤
      2 * exp (-(2 * Fintype.card ι * ε ^ 2 / (u - l) ^ 2)) :=
  (pr_le_add _ fun a ha => (le_abs.1 ha).imp (fun h => by linarith) fun h => by linarith).trans
    ((add_le_add (hoeffding_mean_upper ι μ X h hε) (hoeffding_mean_lower ι μ X h hε)).trans_eq (two_mul _).symm)
/-- The same for a variable in `[-1, 1]`, such as a sign. -/
theorem hoeffding_mean_of_abs_le_one (h : ∀ a, |X a| ≤ 1) (hε : 0 ≤ ε) :
    ((μ.iid ι).pr fun x => ε ≤ |(∑ i, X (x i)) / Fintype.card ι - μ.ex X|) ≤ 2 * exp (-(Fintype.card ι * ε ^ 2 / 2)) :=
  (hoeffding_mean ι μ X (fun a => abs_le.1 (h a)) hε).trans_eq (congrArg (2 * exp ·) (by ring))

end Mean

/-- **Estimating a probability** by its frequency in a sample. -/
theorem hoeffding_frequency (E : α → Prop) [DecidablePred E] (hε : 0 ≤ ε) :
    ((μ.iid ι).pr fun x => ε ≤ |(#{i | E (x i)} : ℝ) / Fintype.card ι - μ.pr E|) ≤
      2 * exp (-(2 * Fintype.card ι * ε ^ 2)) := by
  simpa only [← pr_eq, Finset.sum_boole, sub_zero, one_pow, div_one] using
    hoeffding_mean ι μ (fun a => if E a then 1 else 0) (l := 0) (u := 1) (fun a => by split_ifs <;> norm_num) hε

/-- One sample estimates many bounded functions at once. -/
theorem exists_sample_forall_abs_lt {κ : Type*} (F : Finset κ) (X : κ → α → ℝ) {l u : ℝ}
    (h : ∀ k ∈ F, ∀ a, l ≤ X k a ∧ X k a ≤ u) (hε : 0 ≤ ε)
    (big : #F * (2 * exp (-(2 * Fintype.card ι * ε ^ 2 / (u - l) ^ 2))) < 1) :
    ∃ x : ι → α, (∀ i, x i ∈ μ.support) ∧ ∀ k ∈ F, |(∑ i, X k (x i)) / Fintype.card ι - μ.ex (X k)| < ε := by
  obtain ⟨x, hx, good⟩ := exists_not_of_pr_lt_one _
    ((pr_exists_mem_le_card_mul _ F fun k hk => hoeffding_mean ι μ (X k) (h k hk) hε).trans_lt big)
  exact ⟨x, mem_support_pi.1 hx, fun k hk => not_le.1 fun bad => good ⟨k, hk, bad⟩⟩

end Law

/-! ## Uniform samples -/

variable (ι : Type*) {Ω : Type*} [Fintype ι] [Finite Ω] [Nonempty Ω] {ε : ℝ}

theorem hoeffding_unif_mean (X : Ω → ℝ) {l u : ℝ} (h : ∀ a, l ≤ X a ∧ X a ≤ u) (hε : 0 ≤ ε) :
    ((unif (ι → Ω)).pr fun x => ε ≤ |(∑ i, X (x i)) / Fintype.card ι - (unif Ω).ex X|) ≤
      2 * exp (-(2 * Fintype.card ι * ε ^ 2 / (u - l) ^ 2)) := unif_fun ι Ω ▸ Law.hoeffding_mean ι _ X h hε
theorem hoeffding_unif_frequency (E : Ω → Prop) [DecidablePred E] (hε : 0 ≤ ε) :
    ((unif (ι → Ω)).pr fun x => ε ≤ |(#{i | E (x i)} : ℝ) / Fintype.card ι - (unif Ω).pr E|) ≤
      2 * exp (-(2 * Fintype.card ι * ε ^ 2)) := unif_fun ι Ω ▸ Law.hoeffding_frequency ι _ E hε
