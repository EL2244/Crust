import Shared.Probability.Concentration.Azuma
import Shared.Probability.Concentration.Chernoff

/-!
# Concentration for adaptive processes

Two forms that need no conditioning. In the first, step `i` uses the fresh coin `x i` and may depend in any way on the
earlier coins. In the second, a state is updated step by step and carries a score.
-/

noncomputable section

open Real Finset Function

namespace Law

section Coins
variable {ι : Type*} {A : ι → Type*} [Finite ι] [LinearOrder ι] [DecidableEq ι] (μ : ∀ i, Law (A i)) (S : Finset ι)
  (D : ι → (∀ i, A i) → ℝ) {c : ι → ℝ} {t p ε δ : ℝ}

/-- Factors that ignore the later coins, each of mean at most `c i` over its own coin. -/
theorem ex_prod_le_of_adaptive (past : ∀ i ∈ S, ∀ j, i < j → ∀ x a, D i (update x j a) = D i x)
    (nonneg : ∀ i ∈ S, ∀ x, 0 ≤ D i x) (mean : ∀ i ∈ S, ∀ x, ((μ i).ex fun a => D i (update x i a)) ≤ c i) :
    ((pi μ).ex fun x => ∏ i ∈ S, D i x) ≤ ∏ i ∈ S, c i := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert j S last ih =>
    have hj : j ∉ S := fun h => lt_irrefl j (last j h)
    simp only [forall_mem_insert] at past nonneg mean
    obtain ⟨x₀⟩ := (pi μ).nonempty
    rw [prod_insert hj, ex_pi_update μ j]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih past.2 nonneg.2 mean.2)
      ((ex_nonneg _ _ fun _ => nonneg.1 _).trans (mean.1 x₀)))
    rw [← ex_const_mul]
    refine ex_mono _ fun x => ?_
    rw [(μ j).ex_congr (ψ := fun a => D j (update x j a) * ∏ i ∈ S, D i x) fun a => by
      rw [prod_insert hj, prod_congr rfl fun i hi => past.2 i hi j (last i hi) x a], ex_mul_const]
    exact mul_le_mul_of_nonneg_right (mean.1 x) (prod_nonneg fun i hi => nonneg.2 i hi x)
theorem ex_exp_sum_le_of_adaptive {l : ℝ} (past : ∀ i ∈ S, ∀ j, i < j → ∀ x a, D i (update x j a) = D i x)
    (h : ∀ i ∈ S, ∀ x, ((μ i).ex fun a => exp (l * D i (update x i a))) ≤ exp (c i)) :
    ((pi μ).ex fun x => exp (l * ∑ i ∈ S, D i x)) ≤ exp (∑ i ∈ S, c i) := by
  simp only [mul_sum, exp_sum]
  exact ex_prod_le_of_adaptive μ S (fun i x => exp (l * D i x)) (fun i hi j lt x a => by rw [past i hi j lt])
    (fun _ _ _ => (exp_pos _).le) h
/-- Events that ignore the later coins, each of probability at most `c i` over its own coin. -/
theorem pr_forall_le_of_adaptive (E : ι → (∀ i, A i) → Prop)
    (past : ∀ i ∈ S, ∀ j, i < j → ∀ x a, E i (update x j a) ↔ E i x)
    (h : ∀ i ∈ S, ∀ x, ((μ i).pr fun a => E i (update x i a)) ≤ c i) :
    ((pi μ).pr fun x => ∀ i ∈ S, E i x) ≤ ∏ i ∈ S, c i := by
  classical
  simpa only [prod_boole, ← pr_eq] using ex_prod_le_of_adaptive μ S (fun i x => if E i x then 1 else 0)
    (fun i hi j lt x a => if_congr (past i hi j lt x a) rfl rfl) (fun _ _ _ => by split_ifs <;> norm_num) h

/-- **The Azuma–Hoeffding inequality** for fresh coins. -/
theorem azuma_adaptive {m : ι → ℝ} (past : ∀ i ∈ S, ∀ j, i < j → ∀ x a, D i (update x j a) = D i x)
    (mean : ∀ i ∈ S, ∀ x, ((μ i).ex fun a => D i (update x i a)) ≤ m i)
    (h : ∀ i ∈ S, ∀ x a b, D i (update x i a) - D i (update x i b) ≤ c i) (ht : 0 ≤ t) :
    ((pi μ).pr fun x => ∑ i ∈ S, m i + t ≤ ∑ i ∈ S, D i x) ≤ exp (-(2 * t ^ 2 / ∑ i ∈ S, c i ^ 2)) := by
  rw [← hoeffding_exponent]
  refine (pr_mono _ fun x hx => ?_).trans (pr_ge_le_of_forall_ex_exp_le (X := fun x => ∑ i ∈ S, (D i x - m i)) (fun l hl => ?_) ht)
  · rw [sum_sub_distrib]
    linarith
  simp only [sum_div, sum_mul]
  refine ex_exp_sum_le_of_adaptive μ S (fun i x => D i x - m i) (fun i hi j lt x a => by rw [past i hi j lt]) fun i hi x => ?_
  refine ((subGaussian_of_sub_le (c := c i) fun a _ b _ => by linarith [h i hi x a b]).ex_exp_le l).trans
    (exp_le_exp.2 (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hl ?_)))
  rw [ex_sub, ex_const]
  exact sub_nonpos.2 (mean i hi x)
/-- Adaptive trials in `[0, 1]`, each of mean at most `p`, rarely average `p + ε`. -/
theorem hoeffding_adaptive_upper (past : ∀ i ∈ S, ∀ j, i < j → ∀ x a, D i (update x j a) = D i x)
    (mean : ∀ i ∈ S, ∀ x, ((μ i).ex fun a => D i (update x i a)) ≤ p) (h : ∀ i ∈ S, ∀ x, 0 ≤ D i x ∧ D i x ≤ 1)
    (hε : 0 ≤ ε) : ((pi μ).pr fun x => #S * (p + ε) ≤ ∑ i ∈ S, D i x) ≤ exp (-(2 * #S * ε ^ 2)) := by
  simpa only [sum_const, nsmul_eq_mul, hoeffding_exponent_mul, one_pow, div_one, mul_add] using
    azuma_adaptive μ S D (c := fun _ => 1) (m := fun _ => p) past mean
      (fun i hi x a b => by linarith [(h i hi (update x i a)).2, (h i hi (update x i b)).1]) (mul_nonneg (Nat.cast_nonneg #S) hε)
/-- Adaptive trials in `[0, 1]`, each of mean at least `p`, rarely average only `p - ε`. -/
theorem hoeffding_adaptive_lower (past : ∀ i ∈ S, ∀ j, i < j → ∀ x a, D i (update x j a) = D i x)
    (mean : ∀ i ∈ S, ∀ x, p ≤ (μ i).ex fun a => D i (update x i a)) (h : ∀ i ∈ S, ∀ x, 0 ≤ D i x ∧ D i x ≤ 1)
    (hε : 0 ≤ ε) : ((pi μ).pr fun x => ∑ i ∈ S, D i x ≤ #S * (p - ε)) ≤ exp (-(2 * #S * ε ^ 2)) := by
  refine (pr_mono _ fun x hx => ?_).trans (hoeffding_adaptive_upper μ S (fun i x => 1 - D i x) (p := 1 - p)
    (fun i hi j lt x a => by rw [past i hi j lt]) (fun i hi x => by rw [ex_sub, ex_const]; linarith [mean i hi x])
    (fun i hi x => ⟨sub_nonneg.2 (h i hi x).2, sub_le_self _ (h i hi x).1⟩) hε)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith
/-- The multiplicative Chernoff bound for adaptive trials, upper tail, with a free parameter `z`. -/
theorem chernoff_adaptive_upper {z : ℝ} (past : ∀ i ∈ S, ∀ j, i < j → ∀ x a, D i (update x j a) = D i x)
    (mean : ∀ i ∈ S, ∀ x, ((μ i).ex fun a => D i (update x i a)) ≤ c i) (h : ∀ i ∈ S, ∀ x, 0 ≤ D i x ∧ D i x ≤ 1)
    (hz : 1 ≤ z) (t : ℝ) : ((pi μ).pr fun x => t ≤ ∑ i ∈ S, D i x) ≤ exp ((∑ i ∈ S, c i) * (z - 1) - log z * t) := by
  rw [sum_mul]
  refine pr_ge_le_of_ex_exp_le (log_nonneg hz) (ex_exp_sum_le_of_adaptive μ S D past fun i hi x =>
    (ex_exp_le_coin (fun a _ => h i hi _) _).trans (le_trans ?_ (add_one_le_exp _))) t
  rw [exp_log (by linarith)]
  linarith [mul_le_mul_of_nonneg_right (mean i hi x) (sub_nonneg.2 hz)]
/-- The multiplicative Chernoff bound for adaptive trials, lower tail. -/
theorem chernoff_adaptive_lower (past : ∀ i ∈ S, ∀ j, i < j → ∀ x a, D i (update x j a) = D i x)
    (mean : ∀ i ∈ S, ∀ x, c i ≤ (μ i).ex fun a => D i (update x i a)) (h : ∀ i ∈ S, ∀ x, 0 ≤ D i x ∧ D i x ≤ 1)
    (h0 : 0 ≤ ∑ i ∈ S, c i) (hδ : 0 ≤ δ) :
    ((pi μ).pr fun x => ∑ i ∈ S, D i x ≤ (1 - δ) * ∑ i ∈ S, c i) ≤ exp (-(δ ^ 2 * (∑ i ∈ S, c i) / 2)) := by
  have hl := neg_nonpos.2 hδ
  refine (pr_le_le_of_ex_exp_le hl (ex_exp_sum_le_of_adaptive μ S D (c := fun i => c i * (exp (-δ) - 1)) past fun i hi x =>
    (ex_exp_le_coin (fun a _ => h i hi _) _).trans (le_trans ?_ (add_one_le_exp _))) _).trans (exp_le_exp.2 ?_)
  · linarith [mul_le_mul_of_nonneg_right (mean i hi x) (sub_nonneg.2 (exp_le_one_iff.2 hl))]
  · rw [← sum_mul]
    linarith [mul_le_mul_of_nonneg_left (exp_le_quadratic_of_nonpos hl) h0]

end Coins

/-! ## A state with a score -/

variable {State : ℕ → Type*} {ν : ∀ i, Law (State i)} {K : ∀ i, State i → Law (State (i + 1))} {n : ℕ} {c : ℕ → ℝ}

theorem ex_exp_le_of_chain (step : ∀ i < n, ν (i + 1) = (ν i).bind (K i)) (Φ : ∀ i, State i → ℝ) {l : ℝ}
    (start : ∀ s ∈ (ν 0).support, Φ 0 s = 0)
    (h : ∀ i < n, ∀ s ∈ (ν i).support, ((K i s).ex fun s' => exp (l * (Φ (i + 1) s' - Φ i s))) ≤ exp (c i)) :
    ((ν n).ex fun s => exp (l * Φ n s)) ≤ exp (∑ i ∈ range n, c i) := by
  induction n with
  | zero => exact ex_le_const_support _ fun s hs => by simp [start s hs]
  | succ n ih =>
    rw [step n (by omega), ex_bind, sum_range_succ, exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (fun i _ => step i (by omega)) fun i _ => h i (by omega)) (exp_pos _).le)
    rw [← ex_mul_const]
    refine ex_mono_support _ fun s hs => ?_
    have := h n (by omega) s hs
    simp only [mul_sub, exp_sub, ex_div_const] at this
    exact (div_le_iff₀' (exp_pos _)).1 this
/-- **The Azuma–Hoeffding inequality** for a score that starts at zero, does not rise on average, and in step `i` moves
into an interval of length `c i`. -/
theorem azuma_chain (step : ∀ i < n, ν (i + 1) = (ν i).bind (K i)) (Φ : ∀ i, State i → ℝ) {t : ℝ}
    (start : ∀ s ∈ (ν 0).support, Φ 0 s = 0) (mean : ∀ i < n, ∀ s ∈ (ν i).support, (K i s).ex (Φ (i + 1)) ≤ Φ i s)
    (h : ∀ i < n, ∀ s ∈ (ν i).support, ∀ a ∈ (K i s).support, ∀ b ∈ (K i s).support, Φ (i + 1) a - Φ (i + 1) b ≤ c i)
    (ht : 0 ≤ t) : ((ν n).pr fun s => t ≤ Φ n s) ≤ exp (-(2 * t ^ 2 / ∑ i ∈ range n, c i ^ 2)) := by
  rw [← hoeffding_exponent]
  refine pr_ge_le_of_forall_ex_exp_le (fun l hl => ?_) ht
  simp only [sum_div, sum_mul]
  refine ex_exp_le_of_chain step Φ start fun i hi s hs =>
    ((subGaussian_of_sub_le (c := c i) fun a ha b hb => by linarith [h i hi s hs a ha b hb]).ex_exp_le l).trans
    (exp_le_exp.2 (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hl ?_)))
  rw [ex_sub, ex_const]
  exact sub_nonpos.2 (mean i hi s hs)

end Law
