import SatTimeSpace.Background.Sizes
/-!
# Schoolbook arithmetic

Addition, subtraction, comparison and the bitwise operations go through the digits from the lowest,
with a carry. Multiplication and division go through them from the highest. This file shows that
these methods are correct, and `Arithmetic.lean` that they are fast.
-/
namespace SatTimeSpace.Schoolbook
open Nat (bit bit_val)

/-! ## From the lowest digit, with a carry -/

/-- A function of one digit of each operand and the carry. -/
abbrev Gate := Bool → Bool → Bool → Bool

/-- What is left of the two operands, the carry, and the digits written so far. -/
abbrev Worksheet := ℕ × ℕ × Bool × List Bool

/-- Work out one column. -/
def column (digit carry : Gate) (w : Worksheet) : Worksheet :=
  (w.1 / 2, w.2.1 / 2, carry w.1.bodd w.2.1.bodd w.2.2.1,
    w.2.2.2 ++ [digit w.1.bodd w.2.1.bodd w.2.2.1])

/-- The digits written so far, and then the carry. -/
def result (w : Worksheet) : List Bool := w.2.2.2 ++ [w.2.2.1]

/-- The result of as many columns as the two operands have digits. -/
def ripple (digit carry : Gate) (a b : ℕ) : ℕ :=
  ofBits (result ((a.bits ++ b.bits).foldl (fun w _ => column digit carry w) (a, b, false, [])))

/-- A relation between the operands, the carry and the result may be proved column by column. -/
theorem ripple_induction {digit carry : Gate} (R : ℕ → ℕ → Bool → ℕ → Prop)
    (last : ∀ c, R 0 0 c c.toNat)
    (step : ∀ a b p q c v, R a b (carry p q c) v → R (bit p a) (bit q b) c (bit (digit p q c) v))
    (a b : ℕ) : R a b false (ripple digit carry a b) := by
  have columns (l : List Bool) : ∀ a b c written, a < 2 ^ l.length → b < 2 ^ l.length → ∃ rest,
      result (l.foldl (fun w _ => column digit carry w) (a, b, c, written)) = written ++ rest ∧
      R a b c (ofBits rest) := by
    induction l with
    | nil =>
      intro a b c written ha hb
      rw [Nat.lt_one_iff.1 ha, Nat.lt_one_iff.1 hb]
      exact ⟨[c], rfl, by cases c <;> exact last _⟩
    | cons _ l ih =>
      intro a b c written ha hb
      rw [List.length_cons, Nat.pow_succ] at ha hb
      obtain ⟨rest, writes, holds⟩ := ih (a / 2) (b / 2) (carry a.bodd b.bodd c)
        (written ++ [digit a.bodd b.bodd c]) (by omega) (by omega)
      have := step _ _ _ _ _ _ holds
      simp only [← Nat.div2_val, Nat.bit_bodd_div2, ← ofBits_cons] at this
      exact ⟨digit a.bodd b.bodd c :: rest, writes.trans (List.append_assoc ..), this⟩
  obtain ⟨rest, writes, holds⟩ := columns (a.bits ++ b.bits) a b false []
    (length_bits_le.1 (by simp)) (length_bits_le.1 (by simp))
  rwa [ripple, writes]

def parity : Gate := fun p q c => p ^^ q ^^ c

def borrow : Gate := fun p q c => Bool.atLeastTwo (!p) q c

theorem add_eq (a b : ℕ) : a + b = ripple parity Bool.atLeastTwo a b := by
  refine ripple_induction (fun a b c v => a + b + c.toNat = v) (fun _ => Nat.zero_add _) ?_ a b
  intro a b p q c v
  cases p <;> cases q <;> cases c <;> simp [parity] <;> omega

/-- The smaller number is subtracted without a final borrow. -/
theorem le_iff (a b : ℕ) : b ≤ a ↔ ripple (fun _ _ _ => false) borrow a b = 0 := by
  refine ripple_induction (fun a b c v => b + c.toNat ≤ a ↔ v = 0) (fun _ => by omega) ?_ a b
  intro a b p q c v
  cases p <;> cases q <;> cases c <;> simp [borrow] <;> omega

theorem sub_eq (a b : ℕ) : a - b = if b ≤ a then ripple parity borrow a b else 0 := by
  suffices b + 0 ≤ a → ripple parity borrow a b + b + 0 = a by split <;> omega
  refine ripple_induction (fun a b c v => b + c.toNat ≤ a → v + b + c.toNat = a) (fun _ => by omega)
    ?_ a b
  intro a b p q c v
  cases p <;> cases q <;> cases c <;> simp [parity, borrow] <;> omega

theorem bitwise_eq (f : Bool → Bool → Bool) (zero : f false false = false) (a b : ℕ) :
    Nat.bitwise f a b = ripple (fun p q _ => f p q) (fun _ _ c => c) a b := by
  refine ripple_induction (fun a b c v => c = false → Nat.bitwise f a b = v) (by simp) ?_ a b rfl
  intro a b p q c v higher noCarry
  rw [Nat.bitwise_bit zero, higher noCarry]

/-! ## From the highest digit -/

/-- Long multiplication by `b`: take in the next digit `p`. -/
def mulStep (b : ℕ) (p : Bool) (product : ℕ) : ℕ := product + product + cond p b 0

theorem mulStep_eq (b n : ℕ) (p : Bool) : mulStep b p (n * b) = bit p n * b := by
  rw [mulStep, bit_val, Nat.add_mul, Nat.mul_assoc]
  cases p <;> simp <;> omega

/-- Long division by `b`: bring down the next digit `p`, and update the quotient and the remainder. -/
def divStep (b : ℕ) (p : Bool) (s : ℕ × ℕ) : ℕ × ℕ :=
  if 1 ≤ b ∧ b ≤ bit p s.2 then (bit true s.1, bit p s.2 - b) else (bit false s.1, bit p s.2)

theorem divStep_eq (b n : ℕ) (p : Bool) :
    divStep b p (n / b, n % b) = (bit p n / b, bit p n % b) := by
  rcases Nat.eq_zero_or_pos b with rfl | positive
  · simp [divStep]
  have := Nat.div_add_mod n b
  have := Nat.mod_lt n positive
  have := p.toNat_le
  have := Nat.mul_left_comm b 2 (n / b)
  rw [divStep, eq_comm]
  split
  all_goals
    rw [Prod.mk.injEq, Nat.div_mod_unique positive]
    simp only [bit_val, Bool.toNat_true, Bool.toNat_false, Nat.mul_add] at *
    omega

end SatTimeSpace.Schoolbook
