import Mathlib

/-!
# A long list of numbers as the digits of one number

Lean's kernel is slow on lists and very fast on large natural numbers. If a list is written as the digits of one number
in base `2 ^ w`, then one multiplication convolves two lists, a shift and a mask round all entries, and one remainder adds
them up.
-/

open Finset

namespace PackedLaw

/-- Digit `i` of `x` in base `2 ^ w`, counted from the least significant. -/
def digit (w x i : ℕ) : ℕ := x >>> (w * i) % 2 ^ w

variable {w x n : ℕ}

theorem digit_eq (w x i : ℕ) : digit w x i = x / (2 ^ w) ^ i % 2 ^ w := by
  rw [digit, Nat.shiftRight_eq_div_pow, pow_mul]

@[simp] theorem digit_zero (w i : ℕ) : digit w 0 i = 0 := by simp [digit]

theorem digit_shiftRight (w x k i : ℕ) : digit w (x >>> (w * k)) i = digit w x (k + i) := by
  rw [digit, digit, mul_add, Nat.shiftRight_add]

/-- A number is the sum of its digits with their place values. -/
theorem sum_digit_mul_pow (pos : 0 < w) (long : x ≤ n) : ∑ i ∈ range n, digit w x i * (2 ^ w) ^ i = x := by
  have low (n : ℕ) : ∑ i ∈ range n, digit w x i * (2 ^ w) ^ i = x % (2 ^ w) ^ n := by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, digit_eq, mul_comm]
  rw [low, Nat.mod_eq_of_lt (long.trans_lt (Nat.lt_pow_self (Nat.one_lt_two_pow pos.ne')))]

theorem digit_sum_range {d : ℕ → ℕ} (small : ∀ i, d i < 2 ^ w) (n k : ℕ) :
    digit w (∑ i ∈ range n, d i * (2 ^ w) ^ i) k = if k < n then d k else 0 := by
  induction n generalizing d k with
  | zero => simp
  | succ n ih =>
    have split : ∑ i ∈ range (n + 1), d i * (2 ^ w) ^ i = d 0 + (∑ i ∈ range n, d (i + 1) * (2 ^ w) ^ i) * 2 ^ w := by
      simp only [sum_range_succ' _ n, sum_mul, pow_succ, mul_assoc, pow_zero, mul_one]
      exact add_comm _ _
    rw [split]
    rcases k with _ | k
    · simp [digit, Nat.mod_eq_of_lt (small 0)]
    · rw [digit_eq, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt (small 0), zero_add, ← digit_eq, ih fun i => small (i + 1)]
      simp

/-- If there are no carries, each digit of a sum collects the terms in its place. -/
theorem digit_sum {ι : Type*} (s : Finset ι) (c place : ι → ℕ) (small : ∀ k, ∑ i ∈ s with place i = k, c i < 2 ^ w) (k : ℕ) :
    digit w (∑ i ∈ s, c i * (2 ^ w) ^ place i) k = ∑ i ∈ s with place i = k, c i := by
  have maps (i) (hi : i ∈ s) : place i ∈ range (∑ i ∈ s, place i + k + 1) := by
    have := single_le_sum (f := place) (fun _ _ => Nat.zero_le _) hi
    rw [mem_range]; omega
  refine Eq.trans ?_ ((digit_sum_range small (∑ i ∈ s, place i + k + 1) k).trans (ite_eq_left (by omega)))
  rw [← sum_fiberwise_of_maps_to maps fun i => c i * (2 ^ w) ^ place i]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- Casting out nines. -/
theorem mod_eq_sum_digit (pos : 0 < w) (long : x ≤ n) (small : ∑ i ∈ range n, digit w x i < 2 ^ w - 1) :
    x % (2 ^ w - 1) = ∑ i ∈ range n, digit w x i := by
  have one : ((2 ^ w : ℕ) : ZMod (2 ^ w - 1)) = 1 := by
    have := ZMod.natCast_self (2 ^ w - 1)
    rwa [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one, sub_eq_zero] at this
  rw [← Nat.mod_eq_of_lt small, ← ZMod.natCast_eq_natCast_iff']
  conv_lhs => rw [← sum_digit_mul_pow pos long]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow (2 ^ w), one, one_pow, mul_one]

/-- Divides each of the first `n` digits by `2 ^ b`, rounding down, and drops the others. The base is `2 ^ (b + c)`. -/
def roundDigits (b c n x : ℕ) : ℕ := x >>> b &&& (2 ^ c - 1) * ((1 <<< ((b + c) * n) - 1) / (2 ^ (b + c) - 1))

theorem digit_roundDigits_le {b c : ℕ} (pos : 0 < c) (n x i : ℕ) :
    digit (b + c) (roundDigits b c n x) i * 2 ^ b ≤ digit (b + c) x i := by
  have base : 1 < 2 ^ (b + c) := Nat.one_lt_two_pow (by omega)
  have ones : (1 <<< ((b + c) * n) - 1) / (2 ^ (b + c) - 1) = ∑ i ∈ range n, (2 ^ (b + c)) ^ i := by
    rw [Nat.one_shiftLeft, pow_mul]
    obtain ⟨B, hB⟩ := Nat.exists_eq_add_of_le' base.le
    rw [hB, Nat.add_sub_cancel]
    refine Nat.div_eq_of_eq_mul_left (by omega) (Nat.sub_eq_of_eq_add ?_)
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, pow_succ, ih]; ring
  have and (x y : ℕ) : digit (b + c) (x &&& y) i = digit (b + c) x i &&& digit (b + c) y i := by
    simp only [digit, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]
  have small : 2 ^ c - 1 < 2 ^ (b + c) :=
    (Nat.sub_lt (Nat.two_pow_pos c) one_pos).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  rw [roundDigits, and, ones, mul_sum, digit_sum_range fun _ => small]
  split_ifs
  · have high : digit (b + c) (x >>> b) i % 2 ^ c = digit (b + c) x i / 2 ^ b := by
      rw [digit, digit, ← Nat.shiftRight_add, add_comm b ((b + c) * i), Nat.shiftRight_add, pow_add,
        Nat.mod_mul_left_mod, Nat.mod_mul_right_div_self, Nat.shiftRight_eq_div_pow _ b]
    rw [Nat.and_two_pow_sub_one_eq_mod, high]
    exact Nat.div_mul_le_self _ _
  · simp

end PackedLaw
