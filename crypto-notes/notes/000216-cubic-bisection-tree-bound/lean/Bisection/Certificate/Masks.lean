import Bisection.Certificate.Digits
import Bisection.Certificate.Loops

/-! # Masks, and the two operations that use them on all digits at once -/

namespace Bisection.Certificate

variable {α : Type} {a b width blocks : ℕ}

/-! ## Numbers side by side -/

theorem Short.digit_append (short : Short width a) (b j : ℕ) :
    digit (a + b <<< (84 * width)) j = if j < width then digit a j else digit b (j - width) := by
  have sum (j : ℕ) :
      digit a j + digit (b <<< (84 * width)) j = if j < width then digit a j else digit b (j - width) := by
    obtain h | h := Nat.lt_or_ge j width
    · simp [digit_shiftLeft, h, Nat.not_le.2 h]
    · simp [digit_shiftLeft, h, Nat.not_lt.2 h, short j h]
  rw [digit_add fun j => by rw [sum]; split <;> exact digit_lt _ _, sum]

theorem join_nil (f : α → ℕ) : join width [] f = 0 := rfl

theorem join_cons (i : α) (l : List α) (f : α → ℕ) : join width (i :: l) f = f i + join width l f <<< (84 * width) :=
  rfl

theorem join_map {β : Type} (l : List β) (g : β → α) (f : α → ℕ) :
    join width (l.map g) f = join width l fun i => f (g i) := by
  simp only [join, fold_eq, List.foldr_map]

theorem digit_join {f : α → ℕ} (short : ∀ i, Short width (f i)) (l : List α) (j : ℕ) :
    digit (join width l f) j =
      if j < width * l.length then digit ((l[j / width]?.map f).getD 0) (j % width) else 0 := by
  induction l generalizing j with
  | nil => simp [join_nil]
  | cons i l ih =>
    rw [join_cons, (short i).digit_append, List.length_cons, Nat.mul_succ]
    obtain h | h := Nat.lt_or_ge j width
    · simp [h, Nat.lt_add_left _ h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    obtain rfl | pos := width.eq_zero_or_pos
    · simp [ih]
    · simp [ih, Nat.add_div_right _ pos, Nat.not_lt.2 h]

/-- The column `c` of the block `b` is the digit `width * b + c`. -/
theorem position_eq {c : ℕ} (hb : b < blocks) (hc : c < width) :
    width * b + c < width * blocks ∧ (width * b + c) / width = b ∧ (width * b + c) % width = c :=
  ⟨Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) (Nat.mul_le_mul_left width hb),
    by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero], by simp [Nat.mod_eq_of_lt hc]⟩

theorem digit_join_block {f : α → ℕ} (short : ∀ i, Short width (f i)) {l : List α} {c : ℕ} (hb : b < l.length)
    (hc : c < width) : digit (join width l f) (width * b + c) = digit (f l[b]) c := by
  obtain ⟨inside, block, column⟩ := position_eq hb hc
  rw [digit_join short, ite_eq_left inside, block, column, List.getElem?_eq_getElem hb, Option.map_some, Option.getD_some]

theorem Small.join {f : α → ℕ} (short : ∀ i, Short width (f i)) (small : ∀ i, Small (f i)) (l : List α) :
    Small (join width l f) := fun j => by
  rw [digit_join short]
  split
  · cases l[j / width]?
    exacts [Small.zero _, small _ _]
  · decide

theorem digit_pattern {f : ℕ → ℕ} (fits : ∀ c, f c < 2 ^ 84) (j : ℕ) :
    digit (pattern width blocks f) j = if j < width * blocks then f (j % width) else 0 := by
  have single (c : ℕ) : Short 1 (f c) := fun j h => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [digit_succ, Nat.div_eq_of_lt (fits c), zero_digit]
  have block (c : ℕ) : digit (join 1 (List.range width) f) c = if c < width then f c else 0 := by
    rw [digit_join single, List.length_range, Nat.one_mul, Nat.div_one, Nat.mod_one, digit_zero]
    refine ite_congr rfl (fun h => ?_) fun _ => rfl
    rw [List.getElem?_range h, Option.map_some, Option.getD_some, Nat.mod_eq_of_lt (fits c)]
  rw [pattern, digit_join fun _ c h => by rw [block, ite_eq_right (by omega)], List.length_range]
  refine ite_congr rfl (fun h => ?_) fun _ => rfl
  rw [List.getElem?_range (Nat.div_lt_of_lt_mul h), Option.map_some, Option.getD_some, block,
    ite_eq_left (Nat.mod_lt _ (Nat.pos_of_lt_mul_right h))]

/-! ## Rounding down -/

theorem digit_and_entryMask (a j : ℕ) :
    digit (a &&& entryMask width blocks) j = if j < width * blocks then digit a j % 2 ^ 34 else 0 := by
  rw [digit_and, entryMask, digit_pattern fun _ => by decide]
  split
  exacts [Nat.and_two_pow_sub_one_eq_mod _ _, Nat.and_zero _]

theorem small_and_entryMask (a : ℕ) : Small (a &&& entryMask width blocks) := fun j => by
  rw [digit_and_entryMask]
  split <;> omega

theorem short_and_entryMask (a : ℕ) : Short (width * blocks) (a &&& entryMask width blocks) := fun j h => by
  rw [digit_and_entryMask, ite_eq_right (by omega)]

theorem small_roundDown (a : ℕ) : Small (roundDown (entryMask width blocks) a) := small_and_entryMask _

theorem short_roundDown (a : ℕ) : Short (width * blocks) (roundDown (entryMask width blocks) a) :=
  short_and_entryMask _

theorem digit_roundDown_le (a j : ℕ) : digit (roundDown (entryMask width blocks) a) j * 2 ^ 40 ≤ digit a j := by
  rw [roundDown, Nat.land_eq, Nat.shiftRight_eq, digit_and_entryMask, digit_shiftRight_bits, digit]
  generalize a >>> (84 * j) = rest
  split <;> omega

/-! ## Subtracting -/

/-- Each digit borrows from its own guard bit, which survives if the difference is not negative. The survivors are then
spread into a mask. -/
theorem digit_monus (ha : ∀ j, digit a j < 2 ^ 83) (hb : ∀ j, digit b j < 2 ^ 83) (short : Short width b) {j : ℕ}
    (hj : j < width) : digit (monus (pattern width 1 fun _ => 2 ^ 83) a b) j = digit a j - digit b j := by
  have guard := digit_pattern (width := width) (blocks := 1) (f := fun _ => 2 ^ 83) fun _ => by decide
  generalize (pattern width 1 fun _ => 2 ^ 83) = guards at guard
  have difference (j : ℕ) : digit (a + guards - b) j = digit a j + digit guards j - digit b j := by
    have sum := digit_add (a := a) (b := guards) fun j => by have := ha j; rw [guard]; split <;> omega
    rw [digit_sub fun j => by have := hb j; have := short j; rw [sum, guard]; split <;> omega, sum]
  simp only [monus, Nat.add_eq, Nat.sub_eq, Nat.land_eq, Nat.shiftRight_eq]
  generalize a + guards - b = d at difference
  have sign (j : ℕ) : digit (d &&& guards) j = digit d j / 2 ^ 83 * 2 ^ 83 := by
    have := ha j
    rw [digit_and, difference, guard]
    split
    · rw [Nat.and_two_pow, Nat.toNat_testBit]
      omega
    · rw [Nat.and_zero]
      omega
  generalize d &&& guards = signs at sign
  have lowered (j : ℕ) : digit (signs >>> 83) j = digit d j / 2 ^ 83 := by
    have here := sign j
    have next := sign (j + 1)
    rw [digit] at here
    rw [← digit_shiftRight, digit_succ, digit_zero] at next
    rw [digit_shiftRight_bits]
    generalize signs >>> (84 * j) = rest at here next
    omega
  rw [digit_and, digit_sub fun j => by rw [lowered, sign]; omega, lowered, sign, difference, guard, ite_eq_left (by omega)]
  have := ha j
  have := hb j
  obtain h | h := Nat.lt_or_ge (digit a j) (digit b j)
  · rw [show (digit a j + 2 ^ 83 - digit b j) / 2 ^ 83 = 0 by omega, Nat.zero_mul, Nat.sub_self, Nat.and_zero]
    omega
  · rw [show (digit a j + 2 ^ 83 - digit b j) / 2 ^ 83 = 1 by omega, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
    omega

end Bisection.Certificate
