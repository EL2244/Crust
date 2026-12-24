import Foundations.Math.ExpBounds
import Foundations.Prob.Rare

/-! Hoeffding's inequality for a weighted sum of independent samples of a bounded, mean-zero variable.
Markov's inequality turns the bound on the exponential moment into the tail bound. -/

noncomputable section

namespace Pke

open Real

/-- Chernoff bound: if the exponential moment is sub-Gaussian with variance proxy `a`, the tail is bounded by
`exp (-t ^ 2 / (2 a))`. -/
theorem rare_lt_of_ex_exp_le {Ω : Type} [Finite Ω] [Nonempty Ω] {S : Ω → ℝ} {a t : ℝ} {T : ℕ} (ha : 0 < a)
    (ht : 0 ≤ t) (h : 2 * a * T ≤ t ^ 2) (hS : ∀ l : ℝ, ((unif Ω).ex fun ω => exp (l * S ω)) ≤ exp (l ^ 2 * a / 2)) :
    Rare T fun ω => t < S ω := by
  have hT : (T : ℝ) + (t / a) ^ 2 * a / 2 ≤ t / a * t := by
    have : (T : ℝ) ≤ t ^ 2 / (2 * a) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    refine (add_le_add_left this _).trans_eq ?_
    field_simp
    ring
  have hpow : (2 : ℝ) ^ T ≤ exp T := two_pow_le_exp T
  calc ((unif Ω).pr fun ω => t < S ω) ≤ (unif Ω).pr fun ω => exp (t / a * t) ≤ exp (t / a * S ω) :=
        Law.pr_mono _ fun ω hω => exp_le_exp.2 (mul_le_mul_of_nonneg_left hω.le (div_nonneg ht ha.le))
    _ ≤ exp ((t / a) ^ 2 * a / 2) / exp (t / a * t) :=
        (Law.pr_ge_le _ (fun _ => (exp_pos _).le) (exp_pos _)).trans (by gcongr; exact hS _)
    _ ≤ 1 / exp T := by
        rw [div_le_div_iff₀ (exp_pos _) (exp_pos _), one_mul, ← exp_add, add_comm]
        exact exp_le_exp.2 hT
    _ ≤ 1 / 2 ^ T := by gcongr

variable {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α] {y : α → ℝ} {w : ι → ℝ}

/-- The bound on the exponential moment of the weighted sum. -/
theorem ex_exp_sum_le (h1 : ∀ a, |y a| ≤ 1) (h0 : ∑ a, y a = 0) (w : ι → ℝ) (l : ℝ) :
    ((unif (ι → α)).ex fun X => exp (l * ∑ i, w i * y (X i))) ≤ exp (l ^ 2 * (∑ i, w i ^ 2) / 2) := by
  have factor (c : ℝ) : ((unif α).ex fun a => exp (c * y a)) ≤ exp (c ^ 2 / 2) :=
    calc ((unif α).ex fun a => exp (c * y a)) ≤ (unif α).ex fun a => cosh c + sinh c * y a :=
          Law.ex_mono _ fun a => mul_comm c (y a) ▸ mul_comm (y a) _ ▸ exp_mul_le_cosh_add_mul_sinh (h1 a) c
      _ = cosh c := by
          rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ex_unif, Fintype.expect_eq_sum_div_card, h0]
          simp
      _ ≤ _ := cosh_le_exp_half_sq c
  simp only [Finset.mul_sum, Finset.sum_div, exp_sum, ← mul_assoc, ← mul_pow]
  rw [ex_unif_prod fun i a => exp (l * w i * y a)]
  exact Finset.prod_le_prod₀ (fun _ _ => Law.ex_nonneg _ _ fun _ => (exp_pos _).le) fun _ _ => factor _

/-- The two-sided form of Hoeffding's inequality. -/
theorem rare_lt_abs_sum (h1 : ∀ a, |y a| ≤ 1) (h0 : ∑ a, y a = 0) {a t : ℝ} {T : ℕ} (ha : 0 < a) (ht : 0 ≤ t)
    (h : 2 * a * (T + 1 : ℕ) ≤ t ^ 2) (hw : ∑ i, w i ^ 2 ≤ a) :
    Rare T fun X : ι → α => t < |∑ i, w i * y (X i)| := by
  have upper {y : α → ℝ} (h1 : ∀ a, |y a| ≤ 1) (h0 : ∑ a, y a = 0) :
      Rare (T + 1) fun X : ι → α => t < ∑ i, w i * y (X i) :=
    rare_lt_of_ex_exp_le ha ht h fun l => (ex_exp_sum_le h1 h0 w l).trans (by gcongr)
  exact ((upper h1 h0).or (upper (y := fun a => -y a) (by simpa using h1) (by simpa using h0))).mono
    fun X hX => by simpa using lt_abs.1 hX

omit [Fintype α] in
/-- The empirical frequency of an event in a sample is rarely far from its probability. -/
theorem rare_lt_abs_pr_sub {K : Type} [Fintype K] [Nonempty K] [Finite α] (E : α → Prop) {S T : ℕ} (hS : 0 < S)
    (h : 2 * S ^ 2 * (T + 1) ≤ Fintype.card K) :
    Rare T fun X : K → α => 1 / (S : ℝ) < |((unif K).pr fun k => E (X k)) - (unif α).pr E| := by
  classical
  have := Fintype.ofFinite α
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have tail := rare_lt_abs_sum (w := fun _ : K => 1) (y := fun a => (if E a then 1 else 0) - (unif α).pr E)
    (t := Fintype.card K / S) (T := T)
    (fun a => by
      have := (unif α).pr_nonneg E
      have := (unif α).pr_le_one E
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith)
    (by simp [pr_unif, mul_div_cancel₀ _ hα.ne']) hK (by positivity)
    (by
      have h' : (2 : ℝ) * S ^ 2 * (T + 1 : ℕ) ≤ Fintype.card K := by exact_mod_cast h
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith)
    (by simp)
  refine tail.mono fun X hX => ?_
  have sum : ∑ k, 1 * ((if E (X k) then 1 else 0) - (unif α).pr E) =
      Fintype.card K * (((unif K).pr fun k => E (X k)) - (unif α).pr E) := by
    simp [pr_unif K, mul_sub, mul_div_cancel₀ _ hK.ne']
  rw [sum, abs_mul, abs_of_pos hK, div_eq_mul_one_div]
  gcongr

omit [Fintype α] in
/-- Lower tail bound for a sum of independent samples of a variable that takes values in `[0, L]` and has mean
at least `k`. -/
theorem rare_sum_add_lt [Nonempty ι] [Finite α] {N : α → ℝ} {L k a : ℝ} {T : ℕ} (hL : 0 < L) (h0 : ∀ x, 0 ≤ N x)
    (h1 : ∀ x, N x ≤ L) (hk : k ≤ (unif α).ex N) (ha : 0 ≤ a) (h : 2 * Fintype.card ι * L ^ 2 * (T + 1) ≤ a ^ 2) :
    Rare T fun X : ι → α => ∑ i, N (X i) + a < Fintype.card ι * k := by
  have := Fintype.ofFinite α
  have hι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have tail := rare_lt_abs_sum (w := fun _ : ι => L) (y := fun x => (N x - (unif α).ex N) / L)
    (a := Fintype.card ι * L ^ 2) (T := T)
    (fun x => by
      have := (unif α).ex_nonneg N h0
      have := ((unif α).ex_mono h1).trans_eq (Law.ex_const ..)
      rw [abs_div, abs_of_pos hL, div_le_one hL, abs_le]
      constructor <;> linarith [h0 x, h1 x])
    (by simp [← Finset.sum_div, ex_unif, Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hα.ne'])
    (by positivity) ha (by push_cast; linarith) (by simp)
  refine tail.mono fun X hX => lt_abs.2 (.inr ?_)
  simp only [mul_div_cancel₀ _ hL.ne', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hk hι.le]

end Pke
