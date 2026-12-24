import PermutablePRP.Sampler.Reals
import Shared.Algebra.Polynomial.Differences

/-!
# The logarithm of a huge factorial, to any number of places

The paper uses Stirling's series. We take a more elementary route. Between two powers of two the logarithm is very nearly a
polynomial, and the values of a polynomial at exponentially many consecutive points have a sum in closed form.
-/

noncomputable section
namespace PermutablePRP.Sampling
open Complexity Finset Real
open scoped Nat

/-- On `[0, 1/2]`, each term of the series for `log (1 - x)` gains a binary place. -/
theorem abs_log_series_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) (k : ℕ) :
    |∑ i ∈ range k, x ^ (i + 1) / (i + 1) + log (1 - x)| ≤ 1 / 2 ^ k := by
  have small : |x| ≤ 1 / 2 := (abs_of_nonneg hx.1).trans_le hx.2
  calc _ ≤ |x| ^ (k + 1) / (1 - |x|) := abs_log_sub_add_sum_range_le (by linarith) k
    _ ≤ (1 / 2) ^ (k + 1) / (1 - 1 / 2) := by gcongr
    _ = _ := by rw [_root_.one_div_pow]; ring

/-- The sum of the `d`-th powers below `c`, by Newton's formula. Unlike Faulhaber's, it has no Bernoulli numbers to compute. -/
theorem sum_powers (d c : ℕ) : ∑ j ∈ range c, (j : ℚ) ^ d =
    ∑ k ∈ range (d + 1), c.choose (k + 1) * ∑ l ∈ range (k + 1), (-1) ^ (k - l) * k.choose l * (l : ℚ) ^ d := by
  induction c with
  | zero => simp
  | succ c ih =>
    have newton := Polynomial.eval_natCast_eq_sum_choose (Polynomial.natDegree_X_pow_le (R := ℚ) d) c
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib]
    rw [sum_range_succ _ c, ih, add_comm]
    simpa [fwdDiff_iter_eq_sum_shift] using newton

/-- The last `c` factors of `b !`. -/
theorem log_factorial_sub {b c : ℕ} (le : c ≤ b) :
    log (b ! : ℕ) - log ((b - c)! : ℕ) = c * log b + ∑ j ∈ range c, log (1 - j / b) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have lt : (c : ℝ) < b := Nat.cast_lt.2 le
    have pos : (0 : ℝ) < b := c.cast_nonneg.trans_lt lt
    have factor : (((b - c)! : ℕ) : ℝ) = (b - c) * ((b - (c + 1))! : ℕ) := by
      rw [← Nat.cast_sub (by omega), show b - c = b - (c + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    have := ih (by omega)
    rw [factor, log_mul (sub_pos.2 lt).ne' (by positivity)] at this
    rw [sum_range_succ, one_sub_div pos.ne', log_div (sub_pos.2 lt).ne' pos.ne', Nat.cast_succ]
    linarith

namespace Approximable
variable {α : Type} {e : α → Tree} {b c l m : α → ℕ}

/-- Expand each logarithm in its series, and sum each power over `j` first. -/
theorem sum_log (hb : BTime e b) (hc : BTime e c) (half : ∀ a, 2 * c a ≤ b a + 2) :
    Approximable e fun a => ∑ j ∈ range (c a), log (1 - j / b a) := by
  refine of_limit (rat (q := fun p => -∑ i ∈ range p.2,
    (∑ j ∈ range (c p.1), (j : ℚ) ^ (i + 1)) / (b p.1 : ℚ) ^ (i + 1) / (i + 1)) ?_) hc ?_
  · have choose (a k) : (c a).choose k = (∏ i ∈ range k, (c a - i)) / k ! := by
      rw [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_eq_prod_range]
    simp only [sum_powers, choose]
    polytime
  rintro ⟨a, k⟩
  have each (j) (hj : j ∈ range (c a)) := abs_log_series_le (x := (j : ℕ) / b a) ⟨by positivity,
    div_le_of_le_mul₀ (by positivity) (by positivity) <| by
      have : (2 * j : ℝ) ≤ b a := by have := half a; have := mem_range.1 hj; exact_mod_cast (by omega : 2 * j ≤ b a)
      linarith⟩ k
  refine le_trans (le_of_eq ?_) ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans_eq (by simp)))
  push_cast
  simp only [sum_add_distrib, sum_div, div_pow]
  rw [← abs_neg, sum_comm]
  congr 1
  ring

theorem log_two : Approximable e fun _ => log 2 :=
  (sum_log (BTime.const 2) (BTime.const 2) fun _ => le_rfl).neg.congr fun _ => by
    simp [sum_range_succ, show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num]

/-- The factors from `m` up to a power of two that is at most twice as large. -/
theorem log_factorial_block (hl : PTime e l) (hm : BTime e m) (between : ∀ a, m a ≤ 2 ^ l a ∧ 2 ^ l a ≤ 2 * m a) :
    Approximable e fun a => log ((2 ^ l a)! : ℕ) - log ((m a)! : ℕ) := by
  refine ((rat_mul (q := fun a => ((2 ^ l a - m a : ℕ) : ℚ) * l a) (by polytime) log_two).add
    (sum_log (b := fun a => 2 ^ l a) (c := fun a => 2 ^ l a - m a) (by polytime) (by polytime)
      fun a => by have := between a; omega)).congr fun a => ?_
  simpa [Nat.sub_sub_self (between a).1, mul_assoc] using log_factorial_sub (Nat.sub_le (2 ^ l a) (m a))

/-- **`log m!` can be computed to any number of places from `m` in binary.** -/
theorem log_factorial (hm : BTime e m) : Approximable e fun a => log ((m a)! : ℕ) := by
  have hl : PTime e fun a => Nat.log 2 (max (m a) 1) + 1 := (BTime.log (.const 2) (hm.maxNat (.const 1))).succ
  have whole := sum (y := fun _ i => log ((2 ^ (i + 1))! : ℕ) - log ((2 ^ i)! : ℕ)) hl
    (log_factorial_block (by polytime) (by polytime) fun p => by rw [pow_succ]; omega)
  have excess := log_factorial_block hl (hm.maxNat (.const 1)) fun a =>
    ⟨(Nat.lt_pow_succ_log_self one_lt_two _).le, by have := Nat.pow_log_le_self 2 (by omega : max (m a) 1 ≠ 0); omega⟩
  refine (whole.sub excess).congr fun a => ?_
  rw [sum_range_sub fun i => log ((2 ^ i)! : ℕ), show (max (m a) 1)! = (m a)! by cases m a <;> simp]
  simp

end Approximable
end PermutablePRP.Sampling
