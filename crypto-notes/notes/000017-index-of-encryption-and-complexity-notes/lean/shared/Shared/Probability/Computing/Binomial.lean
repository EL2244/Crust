import Shared.Probability.Concentration.Binomial

/-!
# Exact binomial tails

The number of independent events that occur is compared with a binomial law, whose probabilities the kernel computes
exactly: rewrite with `pr_binomial_eq` and finish with `decide +kernel`.
-/

open Finset

/-- The binomial masses at a rational parameter, in a form that the kernel evaluates quickly. -/
def binomialMassRat (n : ℕ) (p : ℚ) (k : ℕ) : ℚ := (n.descFactorial k / k.factorial : ℕ) * (p ^ k * (1 - p) ^ (n - k))

/-- The probability of an event under the binomial law with a rational parameter. -/
def binomialProbRat (n : ℕ) (p : ℚ) (E : ℕ → Prop) [DecidablePred E] : ℚ := ∑ k ∈ range (n + 1) with E k, binomialMassRat n p k

theorem ex_binomial_eq {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (φ : ℕ → ℝ) :
    (binomial n p).ex φ = ∑ k ∈ range (n + 1), binomialMassRat n p k * φ k := by
  rw [ex_binomial (by exact_mod_cast h0) (by exact_mod_cast h1)]
  simp [binomialMassRat, ← Nat.choose_eq_descFactorial_div_factorial]

theorem pr_binomial_eq {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (E : ℕ → Prop) [DecidablePred E] :
    (binomial n p).pr E = binomialProbRat n p E := by
  rw [Law.pr_eq, ex_binomial_eq h0 h1, binomialProbRat, Rat.cast_sum, sum_filter]
  simp

namespace Law

variable {ι : Type*} [Fintype ι] {α : ι → Type*} (μ : ∀ i, Law (α i)) (E : ∀ i, α i → Prop) [∀ i, DecidablePred (E i)] {p : ℝ}

/-- Replacing independent events, one at a time, by events of probability `p` raises the mean of a function of their count,
if each change of probability has the sign of the function's slope. -/
theorem ex_count_le_ex_binomial (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : Finset ι) {φ : ℕ → ℝ}
    (slope : ∀ i k, 0 ≤ (p - (μ i).pr (E i)) * (φ (k + 1) - φ k)) :
    ((pi μ).ex fun x => φ #{i ∈ S | E i (x i)}) ≤ (binomial #S p).ex φ := by
  classical
  induction S using Finset.induction_on generalizing φ with
  | empty => simp
  | insert j S new ih =>
    have count (x : ∀ i, α i) (a : α j) : φ #{i ∈ insert j S | E i (Function.update x j a i)} =
        if E j a then φ (#{i ∈ S | E i (x i)} + 1) else φ #{i ∈ S | E i (x i)} := by
      have old : {i ∈ S | E i (Function.update x j a i)} = {i ∈ S | E i (x i)} :=
        filter_congr fun i hi => by rw [Function.update_of_ne fun e : i = j => new (e ▸ hi)]
      rw [filter_insert, Function.update_self, old]
      split_ifs
      · rw [card_insert_of_notMem (by simp [new])]
      · rfl
    calc ((pi μ).ex fun x => φ #{i ∈ insert j S | E i (x i)})
        ≤ (pi μ).ex fun x => p * φ (#{i ∈ S | E i (x i)} + 1) + (1 - p) * φ #{i ∈ S | E i (x i)} := by
          rw [ex_pi_update μ j]
          refine ex_mono _ fun x => ?_
          simp only [count, ex_ite]
          linarith [slope j #{i ∈ S | E i (x i)}]
      _ ≤ (binomial #S p).ex fun k => p * φ (k + 1) + (1 - p) * φ k :=
          ih (φ := fun k => p * φ (k + 1) + (1 - p) * φ k) fun i k => by
            linarith [mul_nonneg h0 (slope i (k + 1)), mul_nonneg (sub_nonneg.mpr h1) (slope i k)]
      _ = (binomial #(insert j S) p).ex φ := by
          simp [card_insert_of_notMem new, binomial_succ, ex_coin h0 h1, ex_add, ex_const_mul, add_comm 1]

/-- Independent events of probability at most `p` have at most the upper tail of the binomial law. -/
theorem pr_count_gt_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (rare : ∀ i, (μ i).pr (E i) ≤ p) (k : ℕ) :
    ((pi μ).pr fun x => k < #{i | E i (x i)}) ≤ (binomial (Fintype.card ι) p).pr (k < ·) := by
  rw [pr_eq, pr_eq]
  refine ex_count_le_ex_binomial μ E h0 h1 univ (φ := fun m => if k < m then 1 else 0) fun i m =>
    mul_nonneg (sub_nonneg.mpr (rare i)) ?_
  split_ifs <;> first | omega | norm_num

/-- Independent events of probability at least `p` have at most the lower tail of the binomial law. -/
theorem pr_count_lt_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (likely : ∀ i, p ≤ (μ i).pr (E i)) (k : ℕ) :
    ((pi μ).pr fun x => #{i | E i (x i)} < k) ≤ (binomial (Fintype.card ι) p).pr (· < k) := by
  rw [pr_eq, pr_eq]
  refine ex_count_le_ex_binomial μ E h0 h1 univ (φ := fun m => if m < k then 1 else 0) fun i m =>
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (likely i)) ?_
  split_ifs <;> first | omega | norm_num

end Law
