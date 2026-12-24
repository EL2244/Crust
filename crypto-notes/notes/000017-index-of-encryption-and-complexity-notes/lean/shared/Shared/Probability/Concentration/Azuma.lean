import Shared.Probability.Concentration.Bernstein
import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Concentration.Martingale

/-!
# The inequalities of Azuma and Freedman

`D i` is the gain in step `i`, which is known at time `i + 1`. Each bound holds for all the partial sums at once.
-/

noncomputable section

open Real Finset Function

namespace Law

variable {Ω : Type*} {B : ℕ → Type*} {μ : Law Ω} {F : ∀ i, Ω → B i} {D : ℕ → Ω → ℝ} {n : ℕ} {t : ℝ} {c : ℕ → ℝ}

theorem SubGaussian.ex_exp_le {X : Ω → ℝ} {v : ℝ} (h : μ.SubGaussian X v) (l : ℝ) :
    (μ.ex fun a => exp (l * X a)) ≤ exp (l * μ.ex X + v * l ^ 2 / 2) := by
  have := h l
  simp only [mul_sub, exp_sub, ex_div_const] at this
  rwa [div_le_iff₀' (exp_pos _), ← exp_add] at this

/-- If `C i` is known in advance and bounds the conditional exponential moment of `D i`, then `exp (∑ (D i - C i))` is
a supermartingale, and so is rarely ever large. -/
theorem pr_exists_sum_sub_ge_le {C : ℕ → Ω → ℝ} (hF : IsHistory F) (hD : ∀ i < n, FactorsThrough (D i) (F (i + 1)))
    (hC : ∀ i < n, FactorsThrough (C i) (F i))
    (h : ∀ i < n, ∀ ω ∈ μ.support, μ.condEx (fun ω => exp (D i ω)) (F i) ω ≤ exp (C i ω)) (t : ℝ) :
    (μ.pr fun ω => ∃ k ≤ n, t ≤ ∑ i ∈ range k, (D i ω - C i ω)) ≤ exp (-t) := by
  have known (k : ℕ) (hk : k ≤ n) : FactorsThrough (fun ω => ∑ i ∈ range k, (D i ω - C i ω)) (F k) := fun a b e =>
    Finset.sum_congr rfl fun i hi => by
      have hi := mem_range.1 hi
      rw [hD i (by omega) (hF.of_le (Nat.succ_le_of_lt hi) e), hC i (by omega) (hF.of_le hi.le e)]
  have super : μ.Supermartingale F (fun k ω => exp (∑ i ∈ range k, (D i ω - C i ω))) n := by
    refine ⟨hF, fun k hk a b e => congrArg exp (known k hk e), fun k hk ω hω => ?_⟩
    rw [μ.condEx_congr (X' := fun a => exp (∑ i ∈ range k, (D i ω - C i ω)) * (exp (D k a) / exp (C k ω))) hω
      fun a _ e => by rw [sum_range_succ, exp_add, exp_sub, hC k hk e]; exact congrArg (exp · * _) (known k hk.le e),
      condEx, ex_const_mul, ex_div_const]
    exact mul_le_of_le_one_right (exp_pos _).le ((div_le_one (exp_pos _)).2 (h k hk ω hω))
  simpa [exp_neg] using super.ville (fun _ _ _ => (exp_pos _).le) (exp_pos t)

/-- Azuma's inequality for steps that are sub-Gaussian given the past. -/
theorem azuma_of_subGaussian (hF : IsHistory F) (hD : ∀ i < n, FactorsThrough (D i) (F (i + 1)))
    (mean : ∀ i < n, ∀ ω ∈ μ.support, μ.condEx (D i) (F i) ω ≤ 0)
    (h : ∀ i < n, ∀ ω ∈ μ.support, (μ.cond (F i · = F i ω)).SubGaussian (D i) (c i)) (ht : 0 ≤ t) :
    (μ.pr fun ω => ∃ k ≤ n, t ≤ ∑ i ∈ range k, D i ω) ≤ exp (-(t ^ 2 / (2 * ∑ i ∈ range n, c i))) := by
  rcases le_or_gt (∑ i ∈ range n, c i) 0 with hv | hv
  · exact (μ.pr_le_one _).trans (one_le_exp (neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith))))
  have nonneg (i : ℕ) (hi : i < n) : 0 ≤ c i := by
    obtain ⟨ω, hω⟩ := μ.support_nonempty
    have := (ex_mono _ fun _ => add_one_le_exp _).trans (h i hi ω hω 1)
    rw [ex_add, ex_const_mul, ex_sub, ex_const, ex_const, sub_self, mul_zero, zero_add, one_le_exp_iff] at this
    linarith
  obtain ⟨l, hl, rfl⟩ : ∃ l, 0 ≤ l ∧ t = l * ∑ i ∈ range n, c i := ⟨_, div_nonneg ht hv.le, (div_mul_cancel₀ t hv.ne').symm⟩
  refine (μ.pr_mono fun ω ⟨k, hk, big⟩ => ⟨k, hk, ?_⟩).trans (pr_exists_sum_sub_ge_le (D := fun i ω => l * D i ω)
    (C := fun i _ => c i * l ^ 2 / 2) hF (fun i hi a b e => congrArg (l * ·) (hD i hi e)) (fun _ _ _ _ _ => rfl)
    (fun i hi ω hω => ((h i hi ω hω).ex_exp_le l).trans (exp_le_exp.2
      (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hl (mean i hi ω hω))))) _)
  have part : ∑ i ∈ range k, c i ≤ ∑ i ∈ range n, c i :=
    sum_le_sum_of_subset_of_nonneg (range_mono hk) fun i hi _ => nonneg i (mem_range.1 hi)
  rw [sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_mul,
    show (l * ∑ i ∈ range n, c i) ^ 2 / (2 * ∑ i ∈ range n, c i) = l ^ 2 * (∑ i ∈ range n, c i) / 2 by
      rw [div_eq_iff (by positivity)]; ring]
  linarith [mul_le_mul_of_nonneg_left big hl, mul_le_mul_of_nonneg_left part (sq_nonneg l)]

/-- **The Azuma–Hoeffding inequality**: given the past, step `i` has mean at most zero and lies in an interval of
length `c i`. -/
theorem azuma_hoeffding (hF : IsHistory F) (hD : ∀ i < n, FactorsThrough (D i) (F (i + 1)))
    (mean : ∀ i < n, ∀ ω ∈ μ.support, μ.condEx (D i) (F i) ω ≤ 0)
    (h : ∀ i < n, ∀ a ∈ μ.support, ∀ b ∈ μ.support, F i a = F i b → D i a - D i b ≤ c i) (ht : 0 ≤ t) :
    (μ.pr fun ω => ∃ k ≤ n, t ≤ ∑ i ∈ range k, D i ω) ≤ exp (-(2 * t ^ 2 / ∑ i ∈ range n, c i ^ 2)) := by
  rw [← hoeffding_exponent, sum_div]
  refine azuma_of_subGaussian hF hD mean (fun i hi ω hω => subGaussian_of_sub_le fun a ha b hb => ?_) ht
  rw [mem_support_cond (pr_fiber_pos (F i) hω)] at ha hb
  exact h i hi a ha.1 b hb.1 (ha.2.trans hb.2.symm)
/-- **Azuma's inequality**, for steps of size at most `c i`. -/
theorem azuma (hF : IsHistory F) (hD : ∀ i < n, FactorsThrough (D i) (F (i + 1)))
    (mean : ∀ i < n, ∀ ω ∈ μ.support, μ.condEx (D i) (F i) ω ≤ 0) (h : ∀ i < n, ∀ ω ∈ μ.support, |D i ω| ≤ c i)
    (ht : 0 ≤ t) : (μ.pr fun ω => ∃ k ≤ n, t ≤ ∑ i ∈ range k, D i ω) ≤ exp (-(t ^ 2 / (2 * ∑ i ∈ range n, c i ^ 2))) :=
  azuma_of_subGaussian hF hD mean (fun i hi _ _ => subGaussian_of_abs_le fun a ha => h i hi a (support_cond_subset _ _ ha)) ht
/-- Azuma's inequality for a supermartingale. -/
theorem Supermartingale.azuma {M : ℕ → Ω → ℝ} (hM : μ.Supermartingale F M n)
    (h : ∀ i < n, ∀ ω ∈ μ.support, |M (i + 1) ω - M i ω| ≤ c i) (ht : 0 ≤ t) :
    (μ.pr fun ω => ∃ k ≤ n, t ≤ M k ω - M 0 ω) ≤ exp (-(t ^ 2 / (2 * ∑ i ∈ range n, c i ^ 2))) := by
  refine (μ.pr_mono fun ω ⟨k, hk, big⟩ => ⟨k, hk, big.trans_eq (sum_range_sub (M · ω) k).symm⟩).trans
    (Law.azuma (D := fun i ω => M (i + 1) ω - M i ω) hM.filtration (fun i hi a b e => ?_) (fun i hi ω hω => ?_) h ht)
  · exact congrArg₂ (· - ·) (hM.known _ hi e) (hM.known i hi.le (hM.filtration i e))
  · exact (ex_sub _ _ _).trans_le (sub_nonpos.2 ((hM.step i hi ω hω).trans (μ.condEx_of_known (hM.known i hi.le) hω).ge))
/-- Trials in `[0, 1]`, each of mean at most `p` whatever came before, rarely average `p + ε`. -/
theorem azuma_trials {p ε : ℝ} (hF : IsHistory F) (hD : ∀ i < n, FactorsThrough (D i) (F (i + 1)))
    (mean : ∀ i < n, ∀ ω ∈ μ.support, μ.condEx (D i) (F i) ω ≤ p) (h : ∀ i < n, ∀ ω, 0 ≤ D i ω ∧ D i ω ≤ 1) (hε : 0 ≤ ε) :
    (μ.pr fun ω => n * (p + ε) ≤ ∑ i ∈ range n, D i ω) ≤ exp (-(2 * n * ε ^ 2)) := by
  have := azuma_hoeffding (μ := μ) (n := n) (D := fun i ω => D i ω - p) (c := fun _ => 1) hF
    (fun i hi a b e => congrArg (· - p) (hD i hi e))
    (fun i hi ω hω => by rw [condEx, ex_sub, ex_const]; exact sub_nonpos.2 (mean i hi ω hω))
    (fun i hi a _ b _ _ => by linarith [(h i hi a).2, (h i hi b).1]) (mul_nonneg (Nat.cast_nonneg n) hε)
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hoeffding_exponent_mul, one_pow, div_one] at this
  exact (μ.pr_mono fun ω big => ⟨n, le_rfl, by linarith⟩).trans this

/-- **Freedman's inequality**: the sum is rarely large while the sum of the conditional second moments is small. -/
theorem freedman {b v : ℝ} (hF : IsHistory F) (hD : ∀ i < n, FactorsThrough (D i) (F (i + 1)))
    (mean : ∀ i < n, ∀ ω ∈ μ.support, μ.condEx (D i) (F i) ω ≤ 0) (hb : 0 ≤ b) (h : ∀ i < n, ∀ ω ∈ μ.support, D i ω ≤ b)
    (hv : 0 < v) (ht : 0 ≤ t) :
    (μ.pr fun ω => ∃ k ≤ n, t ≤ ∑ i ∈ range k, D i ω ∧ ∑ i ∈ range k, μ.condEx (fun a => D i a ^ 2) (F i) ω ≤ v) ≤
      exp (-(t ^ 2 / (2 * (v + b * t / 3)))) := by
  obtain ⟨l, hl, small, e⟩ := exists_bernstein_parameter hb hv ht
  refine (μ.pr_mono fun ω ⟨k, hk, big, var⟩ => ⟨k, hk, ?_⟩).trans (pr_exists_sum_sub_ge_le (D := fun i ω => l * D i ω)
    (C := fun i ω => μ.condEx (fun a => D i a ^ 2) (F i) ω * (l ^ 2 / (2 * (1 - l * b / 3)))) hF
    (fun i hi _ _ e => congrArg (l * ·) (hD i hi e)) (fun i _ _ _ e => congrArg (· * _) (μ.condEx_factorsThrough _ (F i) e))
    (fun i hi ω hω => ex_exp_le_bernstein hb (fun a ha => h i hi a (support_cond_subset _ _ ha)) (mean i hi ω hω) hl small) _)
  rw [← e, sum_sub_distrib, ← mul_sum, ← sum_mul]
  exact sub_le_sub (mul_le_mul_of_nonneg_left big hl) (mul_le_mul_of_nonneg_right var (div_nonneg (sq_nonneg l) (by linarith)))

end Law
