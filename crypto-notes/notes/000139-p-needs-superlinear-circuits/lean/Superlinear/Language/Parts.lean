import Superlinear.Definitions

/-! # The parts of the hard language

Names for the quantities in the definition of `lookupParity`, and how much of the input the three arrays fill. -/

namespace Superlinear.Language
open Finset

/-- The number of bits that give the word length, in an input of `n` bits. -/
def headerLength (n : ℕ) : ℕ := Nat.log 2 n / 2

/-- The number of lists in each array: the largest power of two that fits. -/
def listCount (n w : ℕ) : ℕ := 2 ^ Nat.log 2 ((n - headerLength n) / (3 * w * 2 ^ w))

/-- Where word `j` of list `ι` of an array begins. -/
def place (p t w array ι j : ℕ) : ℕ := p + ((array * t + ι) * 2 ^ w + j) * w

/-- The sum of the inner products ⟨Y(ι, a(ι, j)), Z(ι, j)⟩, before it is reduced modulo 2. -/
def lookupSum (x : List Bool) (p t w : ℕ) : ℕ :=
  ∑ ι ∈ range t, ∑ j ∈ range (2 ^ w), ∑ b ∈ range w,
    numberAt x (place p t w 1 ι (numberAt x (place p t w 0 ι j) w) + b) 1 * numberAt x (place p t w 2 ι j + b) 1

/-- The answer is yes when the input is read with the word length `w`. -/
def AcceptsWith (x : List Bool) (w : ℕ) : Prop :=
  w.isPowerOfTwo ∧ w ≤ headerLength x.length ∧ headerLength x.length + 3 * w * 2 ^ w ≤ x.length ∧
    Odd (lookupSum x (headerLength x.length) (listCount x.length w) w)

theorem mem_lookupParity {x : List Bool} : x ∈ lookupParity ↔ AcceptsWith x (numberAt x 0 (headerLength x.length)) :=
  Iff.rfl

theorem four_pow_headerLength_le {n : ℕ} (hn : n ≠ 0) : 4 ^ headerLength n ≤ n :=
  calc 4 ^ headerLength n
    _ = 2 ^ (2 * headerLength n) := (Nat.pow_mul 2 2 _).symm
    _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by omega) (Nat.mul_div_le _ 2)
    _ ≤ n := Nat.pow_log_le_self 2 hn

theorem two_pow_headerLength_le (n : ℕ) : 2 ^ headerLength n ≤ n + 1 :=
  (Nat.pow_le_pow_right two_pos (Nat.div_le_self _ 2)).trans (Nat.pow_log_le_add_one 2 n)

/-- The three arrays fit behind the header, and fill more than half of the room there. -/
theorem listCount_spec {n w : ℕ} (hw : 0 < w) (fits : headerLength n + 3 * w * 2 ^ w ≤ n) :
    headerLength n + 3 * (listCount n w * w * 2 ^ w) ≤ n ∧ n < headerLength n + 6 * (listCount n w * w * 2 ^ w) := by
  have pos : 0 < 3 * w * 2 ^ w := by positivity
  have room : (n - headerLength n) / (3 * w * 2 ^ w) ≠ 0 := (Nat.div_pos (by omega) pos).ne'
  have lower : listCount n w * (3 * w * 2 ^ w) ≤ n - headerLength n :=
    (Nat.le_div_iff_mul_le pos).1 (Nat.pow_log_le_self 2 room)
  have upper : n - headerLength n < listCount n w * 2 * (3 * w * 2 ^ w) :=
    (Nat.div_lt_iff_lt_mul pos).1 (Nat.lt_pow_succ_log_self (b := 2) (by omega) _)
  rw [show listCount n w * (3 * w * 2 ^ w) = 3 * (listCount n w * w * 2 ^ w) by ring] at lower
  rw [show listCount n w * 2 * (3 * w * 2 ^ w) = 6 * (listCount n w * w * 2 ^ w) by ring] at upper
  omega

end Superlinear.Language
