import Mathlib

/-!
# Tables as digits of one number

Lean's kernel is slow at running through a list, but fast at arithmetic on huge numbers. So we store a table of small
numbers as the digits of one number in base `4096`. Entries stay below `2048`, which leaves a spare bit in each digit,
and one subtraction then compares two tables entry by entry.
-/

namespace DegreeFalls.Digits

/-- The digit of `N` at the place `z`. This is the entry `z` of `Nat.digits 4096 N`, found without making that list. -/
def digit (N z : ℕ) : ℕ := N / 4096 ^ z % 4096

variable {a b : ℕ}

theorem digit_zero (N : ℕ) : digit N 0 = N % 4096 := by simp [digit]

theorem digit_succ (N z : ℕ) : digit N (z + 1) = digit (N / 4096) z := by
  simp only [digit, Nat.div_div_eq_div_mul, Nat.pow_succ']

theorem digit_ofDigits {l : List ℕ} (small : ∀ a ∈ l, a < 4096) (z : ℕ) :
    digit (Nat.ofDigits 4096 l) z = l.getD z 0 := by
  rw [digit, Nat.ofDigits_div_pow_eq_ofDigits_drop z (by norm_num) l small, Nat.ofDigits_mod_eq_head!,
    List.head!_eq_head?_getD, List.head?_drop, Nat.default_eq_zero]
  grind [List.getElem_mem]

/-- Addition without carries. -/
theorem digit_add (small : ∀ z, digit a z + digit b z < 4096) (z : ℕ) : digit (a + b) z = digit a z + digit b z := by
  induction z generalizing a b with
  | zero =>
    have := small 0
    simp only [digit_zero] at this ⊢
    omega
  | succ z ih =>
    have := small 0
    simp only [digit_zero] at this
    simp only [digit_succ, show (a + b) / 4096 = a / 4096 + b / 4096 by omega]
    exact ih fun z => by simpa only [digit_succ] using small (z + 1)

/-- Subtraction without borrows. -/
theorem digit_sub (le : ∀ z, digit b z ≤ digit a z) (z : ℕ) : digit (a - b) z = digit a z - digit b z := by
  have whole : ∀ {a b : ℕ}, (∀ z, digit b z ≤ digit a z) → b ≤ a := by
    intro a b le
    induction b using Nat.strongRecOn generalizing a with
    | ind b ih =>
      have last := le 0
      have rest := fun lt => ih (b / 4096) lt (a := a / 4096) fun z => by simpa only [digit_succ] using le (z + 1)
      simp only [digit_zero] at last
      omega
  induction z generalizing a b with
  | zero =>
    have := whole le
    have last := le 0
    simp only [digit_zero] at last ⊢
    omega
  | succ z ih =>
    have last := le 0
    simp only [digit_zero] at last
    simp only [digit_succ, show (a - b) / 4096 = a / 4096 - b / 4096 by omega]
    exact ih fun z => by simpa only [digit_succ] using le (z + 1)

/-- Multiplication by a constant, without carries. -/
theorem digit_mul {c : ℕ} (small : ∀ z, c * digit a z < 4096) (z : ℕ) : digit (c * a) z = c * digit a z := by
  induction c generalizing z with
  | zero => simp [digit]
  | succ c ih =>
    simp only [Nat.add_one_mul] at small ⊢
    replace ih := ih fun z => Nat.lt_of_add_right_lt (small z)
    rw [digit_add fun z => ih z ▸ small z, ih]

theorem digit_mul_pow (a s z : ℕ) : digit (a * 4096 ^ s) z = if s ≤ z then digit a (z - s) else 0 := by
  induction s generalizing z with
  | zero => simp
  | succ s ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    cases z <;> simp [digit_zero, digit_succ, ih]

theorem digit_mod_pow (a s z : ℕ) : digit (a % 4096 ^ s) z = if z < s then digit a z else 0 := by
  induction s generalizing a z with
  | zero => simp [digit, Nat.mod_one]
  | succ s ih =>
    rw [Nat.pow_succ']
    cases z <;> simp [digit_zero, digit_succ, Nat.mod_mul_right_div_self, ih]

/-- A mask of zeros and ones picks out the spare bits. -/
theorem digit_and_div {mask z : ℕ} (bit : digit mask z ≤ 1) (N : ℕ) :
    digit (mask &&& N / 2048) z = min (digit mask z) (digit N z / 2048) := by
  induction z generalizing mask N with
  | zero =>
    simp only [digit_zero] at bit ⊢
    rw [show (mask &&& N / 2048) % 4096 = mask % 4096 &&& N / 2048 % 4096 from Nat.and_mod_two_pow (n := 12)]
    obtain bit | bit : mask % 4096 = 0 ∨ mask % 4096 = 1 := by omega
    · rw [bit, Nat.zero_and, Nat.zero_min]
    · rw [bit, Nat.one_and_eq_mod_two]
      omega
  | succ z ih =>
    simp only [digit_succ] at bit ⊢
    rw [show (mask &&& N / 2048) / 4096 = mask / 4096 &&& N / 2048 / 4096 from Nat.and_div_two_pow (n := 12),
      show N / 2048 / 4096 = N / 4096 / 2048 by omega, ih bit]

/-- **Comparing two tables.** The spare bit of `b + ceiling - a` is set only where `a` has the smaller entry. -/
theorem digit_compare {mask ceiling z : ℕ} (bit : digit mask z ≤ 1) (ha : ∀ z, digit a z ≤ digit ceiling z)
    (hb : ∀ z, digit b z < 2048) (low : ∀ z, digit ceiling z < 2048) :
    digit (mask &&& (b + ceiling - a) / 2048) z ≤ digit mask z ∧
      (digit (mask &&& (b + ceiling - a) / 2048) z ≠ 0 → digit a z < digit b z) := by
  have sum := digit_add (a := b) (b := ceiling) fun z => Nat.add_lt_add (hb z) (low z)
  rw [digit_and_div bit, digit_sub fun z => sum z ▸ Nat.le_add_left_of_le (ha z), sum]
  have := low z
  omega

end DegreeFalls.Digits
