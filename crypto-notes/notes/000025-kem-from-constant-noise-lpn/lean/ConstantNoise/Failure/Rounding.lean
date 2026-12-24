import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Numerical

/-! # Upper bounds that the kernel can compute

A natural number a stands for a / 2^160, and every operation rounds up. Here and in the tables, the innermost loops are
written with bare recursors and bare operations on ℕ, which the kernel runs several times faster. -/

noncomputable section
namespace ConstantNoise.Failure
open Real

/-- The natural number that stands for 1. -/
def one : ℕ := 2 ^ 160

theorem one_pos' : (0 : ℝ) < one := Nat.cast_pos.2 (by decide +kernel)

/-- The real number that `a` stands for. -/
def value (a : ℕ) : ℝ := a / one

theorem value_nonneg (a : ℕ) : 0 ≤ value a := div_nonneg a.cast_nonneg one_pos'.le

theorem value_one : value one = 1 := div_self one_pos'.ne'

theorem value_add (a b : ℕ) : value (a + b) = value a + value b := by simp only [value, Nat.cast_add, add_div]

theorem value_mul (c a : ℕ) : value (c * a) = c * value a := by simp only [value, Nat.cast_mul, mul_div_assoc]

theorem value_sum (f : ℕ → ℕ) (count : ℕ) : value ((List.range count).map f).sum = ∑ i ∈ Finset.range count, value (f i) := by
  simp only [value, ← Finset.sum_div, ← Nat.cast_sum]
  rfl

/-- An upper bound on a / b. -/
def divUp (a b : ℕ) : ℕ := Nat.succ (Nat.div a b)

/-- The minimum. -/
def least (a b : ℕ) : ℕ := Nat.sub a (Nat.sub a b)

theorem least_eq (a b : ℕ) : least a b = if a ≤ b then a else b := by
  show a - (a - b) = _
  split_ifs <;> omega

theorem div_le_value_divUp (a b : ℕ) : value a / b ≤ value (divUp a b) := by
  rcases b.eq_zero_or_pos with rfl | hb
  · simpa using value_nonneg _
  rw [div_le_iff₀ (Nat.cast_pos.2 hb), mul_comm, ← value_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.lt_mul_div_succ a hb).le) one_pos'.le

/-- exp(-x) ≤ (1 + x / N)^(-N) for x = a / b and N = 64^rounds. -/
def expUp (a b rounds : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun b => divUp (Nat.mul one b) (Nat.add b a))
    (fun _ root b => divUp (Nat.pow (root (Nat.mul 64 b)) 64) (one ^ 63)) rounds b

theorem expUp_zero (a b : ℕ) : expUp a b 0 = divUp (one * b) (b + a) := by
  simp only [expUp, Nat.rec_zero, Nat.mul_eq, Nat.add_eq]

theorem expUp_succ (a b rounds : ℕ) : expUp a b (rounds + 1) = divUp (expUp a (64 * b) rounds ^ 64) (one ^ 63) := by
  simp only [expUp, Nat.mul_eq, Nat.pow_eq]

theorem exp_le_value_expUp (a : ℕ) {b : ℕ} (hb : 0 < b) (rounds : ℕ) : exp (-(a / b)) ≤ value (expUp a b rounds) := by
  induction rounds generalizing b with
  | zero =>
    have b0 : (0 : ℝ) < b := Nat.cast_pos.2 hb
    rw [expUp_zero, Nat.mul_comm]
    refine (exp_neg_le_inv_one_add (neg_one_lt_zero.trans_le (by positivity))).trans (le_trans ?_ (div_le_value_divUp _ _))
    rw [value_mul, value_one, mul_one, Nat.cast_add, one_add_div b0.ne', inv_div]
  | succ rounds ih =>
    have power : exp (-(a / b)) = exp (-(a / (64 * b : ℕ))) ^ 64 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [expUp_succ, power]
    refine (pow_le_pow_left₀ (exp_pos _).le (ih (by omega)) 64).trans (le_trans (le_of_eq ?_) (div_le_value_divUp _ _))
    simp only [value, Nat.cast_pow]
    ring

/-- ln 2 < 0.7. -/
theorem exp_le_inv_two_pow {x : ℝ} {n : ℕ} (hx : x ≤ n * -0.7) : exp x ≤ 1 / 2 ^ n := by
  rw [← one_div_pow]
  exact ((exp_le_exp.2 hx).trans_eq (exp_nat_mul _ _)).trans (pow_le_pow_left₀ (exp_pos _).le (by numerical) n)

end ConstantNoise.Failure
