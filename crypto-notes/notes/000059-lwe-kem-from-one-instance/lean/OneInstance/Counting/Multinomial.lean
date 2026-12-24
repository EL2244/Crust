import OneInstance.Counting.Counts
import Shared.Probability.Basic

/-!
# The counts of a vector with independent entries

They have a multinomial distribution. The probability that no count exceeds its limit is a sum over all the ways to fall
short of the limits. This sum is one coefficient in a product of power series, so it can be evaluated without going through
its terms.
-/

namespace OneInstance
open Finset

/-! ## The multinomial distribution -/

open MvPolynomial in
/-- The probability that independent entries have the counts `c`. It is a coefficient of a power of `∑ b, μ.mass b • X b`,
so the multinomial theorem gives its value. -/
theorem pr_counts_eq {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α] (μ : Law α) (c : α → ℕ)
    (total : ∑ b, c b = Fintype.card ι) :
    (μ.iid ι).pr (counts · = c) = (Fintype.card ι).factorial * ∏ b, μ.mass b ^ c b / (c b).factorial := by
  classical
  lift c to α →₀ ℕ using Set.toFinite _
  have term (x : ι → α) :
      (∏ i, μ.mass (x i) • X (x i)).coeff c = if counts x = c then (μ.iid ι).mass x else 0 := by
    rw [prod_smul, prod_by_counts x X, coeff_smul, coeff_prod_X_pow, Law.iid, Law.mass_pi]
    simp [Finsupp.ext_iff, funext_iff, eq_comm]
  calc (μ.iid ι).pr (counts · = c)
    _ = (∏ _ : ι, ∑ b, μ.mass b • X b).coeff c := by
      simp only [Fintype.prod_sum, coeff_sum, term, Law.pr_eq_sum, sum_filter]
    _ = Nat.multinomial univ c * ∏ b, μ.mass b ^ c b := by
      rw [prod_const, coeff_linearCombination_X_pow_of_fintype, ite_eq_left (by simpa [Finsupp.sum_fintype] using total),
        Finsupp.prod_pow, Finsupp.multinomial_eq_of_support_subset (subset_univ _)]
    _ = _ := by
      rw [← total, ← Nat.multinomial_spec, prod_div_distrib]
      push_cast
      field_simp

/-! ## Products of power series, in a form that the kernel can evaluate -/

/-- The coefficients of the product of two power series. -/
def convolve (u v : ℕ → ℕ) : ℕ → ℕ
  | 0 => u 0 * v 0
  | n + 1 => convolve (fun a => u (a + 1)) v n + u 0 * v (n + 1)

theorem convolve_eq (u v : ℕ → ℕ) (n : ℕ) : convolve u v n = ∑ p ∈ antidiagonal n, u p.1 * v p.2 := by
  induction n generalizing u with
  | zero => simp [convolve]
  | succ n shorter => rw [convolve, shorter, Nat.sum_antidiagonal_succ, add_comm]

/-- The coefficients of the product of `k` power series. -/
def convolveAll : (k : ℕ) → (Fin k → ℕ → ℕ) → ℕ → ℕ
  | 0, _ => fun n => if n = 0 then 1 else 0
  | k + 1, u => convolve (u 0) (convolveAll k fun b => u b.succ)

theorem convolveAll_eq {k : ℕ} (u : Fin k → ℕ → ℕ) (n : ℕ) : convolveAll k u n = (∏ b, PowerSeries.mk (u b)).coeff n := by
  induction k generalizing n with
  | zero => simp [convolveAll]
  | succ k fewer => simp [convolveAll, convolve_eq, fewer, Fin.prod_univ_succ, PowerSeries.coeff_mul]

/-- Lower bounds for the probabilities that `A = a`, for all tuples `a` with the sum `n`, add up to such a coefficient. -/
theorem convolveAll_le_pr {Ω : Type} (μ : Law Ω) {k : ℕ} (u : Fin k → ℕ → ℕ) (A : Ω → Fin k → ℕ) (E : Ω → Prop)
    (C : ℝ) (n : ℕ)
    (each : ∀ a : Fin k → ℕ, ∑ b, a b = n → C * ∏ b, (u b (a b) : ℝ) ≤ μ.pr fun ω => E ω ∧ ∀ b, A ω b = a b) :
    C * convolveAll k u n ≤ μ.pr E := calc
  _ = ∑ a ∈ finsuppAntidiag univ n, C * ∏ b, (u b (a b) : ℝ) := by simp [convolveAll_eq, PowerSeries.coeff_prod, mul_sum]
  _ ≤ ∑ a ∈ finsuppAntidiag univ n, μ.pr fun ω => E ω ∧ Finsupp.equivFunOnFinite.symm (A ω) = a :=
    sum_le_sum fun a total => by simpa [Finsupp.ext_iff] using each a (mem_finsuppAntidiag.1 total).1
  _ ≤ μ.pr E := by
    classical
    simp only [Law.pr_eq, ← Law.ex_sum]
    refine μ.ex_mono fun ω => ?_
    by_cases h : E ω <;> simp [h, ite_le_one]

/-! ## No count exceeds its limit -/

/-- A sum over all the ways to fall short of the counts `t` by `short` entries in total. Its terms are the multinomial
probabilities for entries with the weights `w`, without their common denominator. -/
def shortfallSum {k : ℕ} (w t : Fin k → ℕ) (N short : ℕ) : ℕ :=
  N.factorial * (∏ b, w b ^ (t b - short)) * convolveAll k (fun b a => (t b).descFactorial a * w b ^ (short - a)) short

/-- If each entry is `b` with probability `w b / W`, this is a bound for the probability that no count exceeds `t b`. -/
theorem shortfallSum_le_pr {ι : Type} [Fintype ι] {k : ℕ} (μ : Law (Fin k)) {w t : Fin k → ℕ} {W N short : ℕ}
    (weights : ∀ b, μ.mass b = w b / W) (length : Fintype.card ι = N) (total : ∑ b, t b = N + short)
    (room : ∀ b, short ≤ t b) :
    (shortfallSum w t N short : ℝ) / ((∏ b, (t b).factorial) * W ^ N : ℕ) ≤ (μ.iid ι).pr fun x => ∀ b, counts x b ≤ t b := by
  refine le_of_eq_of_le ?_ (convolveAll_le_pr _ (fun b a => (t b).descFactorial a * w b ^ (short - a))
    (fun x b => t b - counts x b) _ (N.factorial * (∏ b, (w b : ℝ) ^ (t b - short) / (t b).factorial) / W ^ N) short ?_)
  · rw [shortfallSum, prod_div_distrib]
    push_cast
    ring
  intro a shortfall
  have small (b) : a b ≤ short := shortfall ▸ single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ b)
  have rest : ∑ b, (t b - a b) = N := by
    rw [sum_tsub_distrib _ fun b _ => (small b).trans (room b), total, shortfall, Nat.add_sub_cancel]
  have factor (b) : μ.mass b ^ (t b - a b) / (t b - a b).factorial = (w b : ℝ) ^ (t b - short) / (t b).factorial *
      ((t b).descFactorial (a b) * w b ^ (short - a b) : ℕ) / (W : ℝ) ^ (t b - a b) := by
    have factorial := Nat.factorial_mul_descFactorial ((small b).trans (room b))
    have power : (w b : ℝ) ^ (t b - a b) = w b ^ (t b - short) * w b ^ (short - a b) := by
      rw [← pow_add, Nat.sub_add_sub_cancel (room b) (small b)]
    have nonzero : ((t b).descFactorial (a b) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (right_ne_zero_of_mul (factorial.trans_ne (t b).factorial_ne_zero))
    rw [weights, div_pow, power, ← factorial, ← mul_div_mul_right _ _ nonzero]
    push_cast
    ring
  refine le_of_eq_of_le ?_ (Law.pr_mono _ (E := (counts · = fun b => t b - a b)) fun x same => ?_)
  · rw [pr_counts_eq μ _ (rest.trans length.symm), length, prod_congr rfl fun b _ => factor b,
      prod_div_distrib _ fun b => (W : ℝ) ^ (t b - a b), prod_pow_eq_pow_sum, rest, prod_mul_distrib]
    ring
  · simp only [show counts x = _ from same]
    exact ⟨fun b => Nat.sub_le _ _, fun b => Nat.sub_sub_self ((small b).trans (room b))⟩

end OneInstance
