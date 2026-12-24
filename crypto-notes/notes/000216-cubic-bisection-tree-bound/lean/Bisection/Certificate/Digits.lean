import Mathlib
import Bisection.Certificate.Packed

/-! # Arithmetic digit by digit

As long as nothing is carried, the sum of two numbers has the sums of their digits as its digits, and their product has
the convolution. -/

open Finset

namespace Bisection.Certificate

variable {α : Type} {a b n L : ℕ} {f g : ℕ → ℕ}

theorem digit_lt (n j : ℕ) : digit n j < 2 ^ 84 := Nat.mod_lt _ (by decide)

@[simp] theorem zero_digit (j : ℕ) : digit 0 j = 0 := by simp [digit]

theorem digit_zero (n : ℕ) : digit n 0 = n % 2 ^ 84 := by simp [digit]

theorem testBit_digit (n j k : ℕ) : (digit n j).testBit k = (decide (k < 84) && n.testBit (84 * j + k)) := by
  rw [digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

/-! ## Bitwise operations and shifts -/

theorem digit_and (a b j : ℕ) : digit (a &&& b) j = digit a j &&& digit b j := by
  simp only [digit, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

theorem digit_xor (a b j : ℕ) : digit (a ^^^ b) j = digit a j ^^^ digit b j := by
  simp only [digit, Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]

theorem digit_shiftRight (n k j : ℕ) : digit (n >>> (84 * k)) j = digit n (k + j) := by
  simp only [digit, Nat.mul_add, Nat.shiftRight_add]

theorem digit_shiftLeft (n k j : ℕ) : digit (n <<< (84 * k)) j = if k ≤ j then digit n (j - k) else 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  split
  · simp [testBit_digit, show 84 * k ≤ 84 * j + i by omega, show 84 * j + i - 84 * k = 84 * (j - k) + i by omega]
  · simp [testBit_digit]
    omega

theorem digit_succ (n j : ℕ) : digit n (j + 1) = digit (n / 2 ^ 84) j := by
  rw [Nat.add_comm, ← digit_shiftRight, Nat.shiftRight_eq_div_pow]

/-- After a shift by any number of bits. -/
theorem digit_shiftRight_bits (n p j : ℕ) : digit (n >>> p) j = n >>> (84 * j) / 2 ^ p % 2 ^ 84 := by
  rw [digit, ← Nat.shiftRight_add, Nat.add_comm, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ p]

theorem digit_select {mask j : ℕ} {p : Prop} [Decidable p] (h : digit mask j = if p then 2 ^ 84 - 1 else 0) (a b : ℕ) :
    digit (select mask a b) j = if p then digit a j else digit b j := by
  rw [select, Nat.xor_eq, Nat.land_eq, Nat.xor_eq, digit_xor, digit_and, h]
  split
  · rw [Nat.and_two_pow_sub_one_of_lt_two_pow (digit_lt _ _), digit_xor, Nat.xor_comm (digit a j), ← Nat.xor_assoc]
    simp
  · simp

/-! ## Sums, differences and products -/

theorem digit_add (fits : ∀ j, digit a j + digit b j < 2 ^ 84) (j : ℕ) : digit (a + b) j = digit a j + digit b j := by
  induction j generalizing a b <;> have lowest := fits 0 <;> simp only [digit_zero] at lowest ⊢
  case zero => omega
  case succ j ih =>
    simp only [digit_succ]
    rw [← ih fun j => by simpa only [digit_succ] using fits (j + 1)]
    exact congrArg (digit · j) (by omega)

theorem le_of_digit_le (le : ∀ j, digit b j ≤ digit a j) : b ≤ a := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    obtain rfl | pos := b.eq_zero_or_pos
    · exact a.zero_le
    have lowest := le 0
    have rest := ih (b / 2 ^ 84) (by omega) (a := a / 2 ^ 84) fun j => by simpa only [digit_succ] using le (j + 1)
    simp only [digit_zero] at lowest
    omega

theorem digit_sub (le : ∀ j, digit b j ≤ digit a j) (j : ℕ) : digit (a - b) j = digit a j - digit b j := by
  induction j generalizing a b <;> have lowest := le 0 <;> have := le_of_digit_le le <;>
    simp only [digit_zero] at lowest ⊢
  case zero => omega
  case succ j ih =>
    simp only [digit_succ]
    rw [← ih fun j => by simpa only [digit_succ] using le (j + 1)]
    exact congrArg (digit · j) (by omega)

/-- The digits of `n` are the values of `f`, unless one of these is too large for a digit. -/
def Spells (n : ℕ) (f : ℕ → ℕ) : Prop := (∀ j, f j < 2 ^ 84) → ∀ j, digit n j = f j

theorem spells_digit (n : ℕ) : Spells n (digit n) := fun _ _ => rfl

theorem Spells.zero : Spells 0 fun _ => 0 := fun _ => zero_digit

theorem Spells.add (ha : Spells a f) (hb : Spells b g) : Spells (a + b) fun j => f j + g j := fun fits j => by
  have ha := ha fun j => (Nat.le_add_right _ _).trans_lt (fits j)
  have hb := hb fun j => (Nat.le_add_left _ _).trans_lt (fits j)
  rw [digit_add (by simpa only [ha, hb] using fits), ha, hb]

theorem Spells.const_mul (ha : Spells a f) (w : ℕ) : Spells (w * a) fun j => w * f j := by
  induction w with
  | zero => simpa only [Nat.zero_mul] using Spells.zero
  | succ w ih => simpa only [Nat.succ_mul] using ih.add ha

theorem Spells.list_sum {n : α → ℕ} {f : α → ℕ → ℕ} (h : ∀ i, Spells (n i) (f i)) (l : List α) :
    Spells (l.map n).sum fun j => (l.map (f · j)).sum := by
  induction l with
  | nil => exact .zero
  | cons i l ih => exact (h i).add ih

/-- The number `n` has at most `L` digits. -/
def Short (L n : ℕ) : Prop := ∀ j, L ≤ j → digit n j = 0

/-- Long multiplication. -/
theorem Short.spells_mul (short : Short L a) (b : ℕ) :
    Spells (a * b) fun j => ∑ k ∈ range L, digit a k * digit (b <<< (84 * k)) j := by
  induction L generalizing a b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.1 (le_of_digit_le fun j => by simp [short j])
    simpa using Spells.zero
  | succ L ih =>
    have rest := ih (a := a / 2 ^ 84) (fun j h => by rw [← digit_succ, short _ (by omega)]) (b <<< 84)
    have split : a * b = a / 2 ^ 84 * b <<< 84 + digit a 0 * b := by
      rw [digit_zero, Nat.shiftLeft_eq, Nat.mul_comm b, ← Nat.mul_assoc, ← Nat.add_mul, Nat.div_add_mod']
    simpa only [split, sum_range_succ', digit_succ, Nat.mul_succ, Nat.add_comm _ 84, Nat.shiftLeft_add, Nat.mul_zero,
      Nat.shiftLeft_zero] using rest.add ((spells_digit b).const_mul (digit a 0))

/-! ## Small digits -/

/-- All digits of `n` are below `2 ^ 34`. -/
def Small (n : ℕ) : Prop := ∀ j, digit n j < 2 ^ 34

theorem Small.zero : Small 0 := fun j => by simp

theorem Small.shiftRight (small : Small n) (k : ℕ) : Small (n >>> (84 * k)) := fun j => by
  rw [digit_shiftRight]
  exact small _

theorem Small.shiftLeft (small : Small n) (k : ℕ) : Small (n <<< (84 * k)) := fun j => by
  rw [digit_shiftLeft]
  split
  exacts [small _, by decide]

theorem Small.select (ha : Small a) (hb : Small b) (mask : ℕ) : Small (select mask a b) := fun j => by
  rw [Certificate.select, Nat.xor_eq, Nat.land_eq, Nat.xor_eq, digit_xor, digit_and, digit_xor]
  exact Nat.xor_lt_two_pow (hb j) (Nat.and_le_left.trans_lt (Nat.xor_lt_two_pow (ha j) (hb j)))

theorem Small.convolution_le (ha : Small a) (hb : Small b) (L j : ℕ) :
    ∑ k ∈ range L, digit a k * digit (b <<< (84 * k)) j ≤ L * (2 ^ 34 * 2 ^ 34) :=
  (sum_le_card_nsmul _ _ _ fun k _ => Nat.mul_le_mul (ha k).le (hb.shiftLeft k j).le).trans_eq (by simp)

end Bisection.Certificate
