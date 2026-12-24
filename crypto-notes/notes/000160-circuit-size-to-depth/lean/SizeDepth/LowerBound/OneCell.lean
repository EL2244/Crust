import Shared.Complexity.Machines.Basic

/-!
# Checking one cell of a tape

Someone claims that a head read, wrote and moved in a certain way. To check the claim for one cell, it is enough to keep the
content of that cell, and the distance from the cell to the head in a binary counter. The table of all the digits of this
counter at all times is determined by local rules.
-/

namespace SizeDepth.Reduction

open Complexity

/-- What a head does in one step. -/
structure Access where
  (read write : Option Bool)
  move : Move

variable (t : ℕ → Access) (p : ℤ) (s : Option Bool)

/-- Where the head is after `k` steps. -/
def position : ℕ → ℤ
  | 0 => 0
  | k + 1 => position k + (t k).move.offset

/-- What the cell `p` holds after `k` steps, if it holds `s` at the start. -/
def content : ℕ → Option Bool
  | 0 => s
  | k + 1 => if p = position t k then (t k).write else content k

/-- Whenever the head is on the cell `p` in the first `r` steps, it reads what is there. -/
def ReadsRight (r : ℕ) : Prop := ∀ k < r, p = position t k → (t k).read = content t p s k

theorem natAbs_position_le (k : ℕ) : (position t k).natAbs ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => have := (t k).move.natAbs_offset_le; rw [position]; omega

instance : Fintype Move := derive_fintype% _

/-- The entry of the table for one digit of the counter at one time. -/
structure Digit where
  bit : Bool
  /-- What this step adds to the digit: -1, 0 or 1. -/
  carry : Move
  /-- All lower digits are zero. -/
  zeros : Bool
  /-- The content of the cell. It is looked at only in the entry above the highest digit. -/
  held : Option Bool
deriving Fintype

instance : Nonempty Digit := ⟨false, .stay, false, none⟩

namespace Digit

/-- The movement of the head is added to the lowest digit. -/
def Lowest (d : Digit) (a : Access) : Prop := d.carry = a.move ∧ d.zeros = true

/-- A digit determines its own next value and what is passed to the digit above. -/
def Adds (d next above : Digit) : Prop :=
  d.bit.toNat + d.carry.offset = next.bit.toNat + 2 * above.carry.offset ∧ above.zeros = (d.zeros && !d.bit)

/-- If all digits are zero, the head is on the cell. -/
def Highest (d next : Digit) (a : Access) : Prop :=
  next.held = (if d.zeros then a.write else d.held) ∧ (d.zeros → a.read = d.held)

end Digit

/-- The table `g`, with an entry `g i k` for the digit `i` at the time `k`, obeys the local rules. The counter has `L` digits
and starts with `bits`. -/
def Follows (bits : ℕ → Bool) (L r : ℕ) (g : ℕ → ℕ → Digit) : Prop :=
  (∀ i < L, (g i 0).bit = bits i) ∧ (∀ k < r, (g 0 k).Lowest (t k)) ∧
    (∀ i < L, ∀ k < r, (g i k).Adds (g i (k + 1)) (g (i + 1) k)) ∧ ∀ k < r, (g L k).Highest (g L (k + 1)) (t k)

theorem shiftRight_succ (d : ℤ) (i : ℕ) : d >>> (i + 1) = (d >>> i) / 2 :=
  (Int.shiftRight_add d i 1).trans (Int.shiftRight_eq_div_pow _ 1)

theorem toNat_testBit (d : ℤ) (i : ℕ) : ((d.testBit i).toNat : ℤ) = (d >>> i) % 2 := by
  rcases d with n | n <;> have := n.toNat_testBit i <;> rw [← Nat.shiftRight_eq_div_pow] at this
  · exact congrArg Nat.cast this
  · rw [Int.testBit, Int.negSucc_shiftRight]
    generalize n >>> i = m, n.testBit i = b at this
    cases b <;> simp at this ⊢ <;> omega

theorem digits_eq_false_iff {L : ℕ} {d : ℤ} (small : d.natAbs < 2 ^ L) : (∀ i < L, d.testBit i = false) ↔ d = 0 := by
  induction L generalizing d with
  | zero => simpa using small
  | succ L ih =>
    cases d using Int.bitCasesOn with | _ b d
    simp only [Nat.forall_lt_succ_left, Int.testBit_bit_zero, Int.testBit_bit_succ]
    rw [Int.bit_val] at small ⊢
    cases b
    · simp [ih (d := d) (by rw [Bool.cond_false] at small; omega)]
    · simp; omega

/-- Any `L + 1` digits belong to a small integer. -/
theorem exists_digits (L : ℕ) (bits : ℕ → Bool) :
    ∃ d : ℤ, -(2 ^ L : ℕ) ≤ d ∧ d < (2 ^ L : ℕ) ∧ ∀ i < L + 1, d.testBit i = bits i := by
  have := Nat.ofBits_lt_two_pow fun i : Fin (L + 1) => bits i
  refine ⟨.ofBits fun i : Fin (L + 1) => bits i, ?_, ?_, fun _ => Int.testBit_ofBits_lt⟩ <;>
    rw [Int.ofBits, Int.subNatNat_eq_coe, Int.ofNat_eq_natCast] <;> omega

theorem exists_carry (i k : ℕ) :
    ∃ m : Move, (position t k - p) >>> i + m.offset = (position t (k + 1) - p) >>> i := by
  induction i with
  | zero => exact ⟨(t k).move, by simp only [Int.shiftRight_zero, position]; omega⟩
  | succ i ih =>
    obtain ⟨m, eq⟩ := ih
    have small := m.natAbs_offset_le
    by_contra none
    have left := not_exists.1 none .left
    have stay := not_exists.1 none .stay
    have right := not_exists.1 none .right
    simp only [shiftRight_succ, Move.offset] at left stay right
    omega

/-- The true table. -/
noncomputable def counter (i k : ℕ) : Digit where
  bit := (position t k - p).testBit i
  carry := (exists_carry t p i k).choose
  zeros := ∀ j < i, (position t k - p).testBit j = false
  held := content t p s k

theorem offset_injective : Function.Injective Move.offset := by
  rintro (_ | _ | _) (_ | _ | _) <;> simp [Move.offset]

theorem counter_lowest (k : ℕ) : (counter t p s 0 k).Lowest (t k) := by
  have carry : _ + (counter t p s 0 k).carry.offset = _ := (exists_carry t p 0 k).choose_spec
  rw [Int.shiftRight_zero, Int.shiftRight_zero, position] at carry
  exact ⟨offset_injective (by omega), by simp [counter]⟩

theorem counter_adds (i k : ℕ) : (counter t p s i k).Adds (counter t p s i (k + 1)) (counter t p s (i + 1) k) := by
  have carry : _ + (counter t p s i k).carry.offset = _ := (exists_carry t p i k).choose_spec
  have above : _ + (counter t p s (i + 1) k).carry.offset = _ := (exists_carry t p (i + 1) k).choose_spec
  rw [shiftRight_succ, shiftRight_succ] at above
  have bit (k) : ((counter t p s i k).bit.toNat : ℤ) = _ := toNat_testBit (position t k - p) i
  refine ⟨by rw [bit, bit]; omega, ?_⟩
  simp only [counter, Nat.forall_lt_succ_right]
  simp

variable {t p} {bits : ℕ → Bool} {L r : ℕ} {g : ℕ → ℕ → Digit}

theorem counter_zeros (near : p.natAbs + r ≤ 2 ^ L) {k : ℕ} (hk : k < r) : (counter t p s L k).zeros ↔ p = position t k := by
  have := natAbs_position_le t k
  rw [counter, decide_eq_true_iff, digits_eq_false_iff (by omega)]
  omega

/-- If the head reads right, then the true table obeys the rules. -/
theorem ReadsRight.follows {s} (h : ReadsRight t p s r) (near : p.natAbs + r ≤ 2 ^ L) (start : ∀ i < L, (-p).testBit i = bits i)
    (hg : ∀ i, ∀ k ≤ r, g i k = counter t p s i k) : Follows t bits L r g := by
  refine ⟨fun i hi => ?_, fun k hk => ?_, fun i _ k hk => ?_, fun k hk => ?_⟩
  · simpa [hg, counter, position] using start i hi
  · rw [hg _ k hk.le]; exact counter_lowest ..
  · rw [hg _ k hk.le, hg _ k hk.le, hg _ _ hk]; exact counter_adds ..
  · simp only [hg _ k hk.le, hg _ _ hk, Digit.Highest, counter_zeros s near hk]
    exact ⟨rfl, h k hk⟩

/-- The rules leave no choice for the counter. -/
theorem Follows.eq_counter (h : Follows t (-p).testBit L r g) :
    ∀ i ≤ L, ∀ k < r, (g i k).carry = (counter t p s i k).carry ∧ (g i k).zeros = (counter t p s i k).zeros := by
  obtain ⟨start, lowest, adds, -⟩ := h
  intro i
  induction i with
  | zero => exact fun _ k hk => ⟨(lowest k hk).1.trans (counter_lowest ..).1.symm, (lowest k hk).2.trans (counter_lowest ..).2.symm⟩
  | succ i ih =>
    intro hi
    have step {k} (hk : k < r) (same : (g i k).bit = (counter t p s i k).bit) :
        (g i (k + 1)).bit = (counter t p s i (k + 1)).bit ∧ (g (i + 1) k).carry = (counter t p s (i + 1) k).carry := by
      have sum := (adds i hi k hk).1
      rw [same, (ih (by omega) k hk).1, (counter_adds t p s i k).1] at sum
      rw [← offset_injective.eq_iff]
      revert sum
      cases (g i (k + 1)).bit <;> cases (counter t p s i (k + 1)).bit <;> simp <;> omega
    have bit (k) (hk : k ≤ r) : (g i k).bit = (counter t p s i k).bit := by
      induction k with
      | zero => simpa [counter, position] using start i hi
      | succ k ih => exact (step hk (ih (by omega))).1
    refine fun k hk => ⟨(step hk (bit k hk.le)).2, ?_⟩
    rw [(adds i hi k hk).2, (counter_adds t p s i k).2, bit k hk.le, (ih (by omega) k hk).2]

/-- If some table obeys the rules, then the head reads right, and the table ends with the content of the cell. -/
theorem Follows.readsRight (h : Follows t (-p).testBit L r g) (near : p.natAbs + r ≤ 2 ^ L) :
    ReadsRight t p (g L 0).held r ∧ (g L r).held = content t p (g L 0).held r := by
  have here {k} (hk : k < r) : (g L k).zeros ↔ p = position t k := by
    rw [(h.eq_counter none L le_rfl k hk).2, counter_zeros none near hk]
  have held (k) (hk : k ≤ r) : (g L k).held = content t p (g L 0).held k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [(h.2.2.2 k hk).1, content, ← ih (by omega)]; simp only [here hk]
  exact ⟨fun k hk on => ((h.2.2.2 k hk).2 ((here hk).2 on)).trans (held k hk.le), held r le_rfl⟩

end SizeDepth.Reduction
