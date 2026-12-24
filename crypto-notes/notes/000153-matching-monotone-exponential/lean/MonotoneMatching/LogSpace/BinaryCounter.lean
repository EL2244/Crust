import MonotoneMatching.LogSpace.Programs

/-!
# Counting in binary on a stack

The stack `some r` holds the register `r`, and the stack `none` is scratch space for the carries. The number `v` is written as the
binary digits of `v + 1`, with the lowest on top and without the leading one. So zero is the empty stack.
-/

namespace MonotoneMatching.Program

open Complexity Function List

/-- Adds one to a number in binary. -/
def nextDigits : List Bool → List Bool
  | [] => [false]
  | false :: l => true :: l
  | true :: l => false :: nextDigits l

/-- The stack that holds a number. -/
def digits : ℕ → List Bool
  | 0 => []
  | v + 1 => nextDigits (digits v)

/-- The carry passes a run of ones, and then either leaves the number or stops at a zero. -/
theorem nextDigits_cases (l : List Bool) : ∃ j, l = replicate j true ++ [] ∧ nextDigits l = replicate (j + 1) false ++ [] ∨
    ∃ rest, l = replicate j true ++ false :: rest ∧ nextDigits l = replicate j false ++ true :: rest := by
  fun_induction nextDigits l with
  | case1 => exact ⟨0, .inl ⟨rfl, rfl⟩⟩
  | case2 l => exact ⟨0, .inr ⟨l, rfl, rfl⟩⟩
  | case3 l ih =>
    obtain ⟨j, ⟨before, after⟩ | ⟨rest, before, after⟩⟩ := ih
    · exact ⟨j + 1, .inl ⟨congrArg _ before, congrArg _ after⟩⟩
    · exact ⟨j + 1, .inr ⟨rest, congrArg _ before, congrArg _ after⟩⟩

theorem isSome_head?_digits (v : ℕ) : (digits v).head?.isSome = decide (v ≠ 0) := by
  cases v with
  | zero => rfl
  | succ v => rw [digits]; fun_cases nextDigits (digits v) <;> rfl

theorem length_digits_le {v h : ℕ} (small : v < 2 ^ h) : (digits v).length ≤ h := by
  let value (l : List Bool) : ℕ := l.foldr (fun b n => 2 * n + b.toNat) 1
  have value_next (l : List Bool) : value (nextDigits l) = value l + 1 := by
    fun_induction nextDigits l <;> simp_all [value, Nat.mul_add]
  have value_digits (v : ℕ) : value (digits v) = v + 1 := v.rec rfl fun v ih => by rw [digits, value_next, ih]
  have le_value (l : List Bool) : 2 ^ l.length ≤ value l := by
    induction l with
    | nil => exact le_rfl
    | cons b l ih => exact le_trans (by rw [length_cons]; omega) (Nat.le_add_right (2 * value l) _)
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 ((le_value _).trans ((value_digits v).le.trans small))

/-! ## The programs -/

/-- Applies an operation to a stack. -/
def change (k : Option ℕ) (op : StackOp) : Program (Option ℕ) := act { stack := k, op }

/-- The test whether a stack is not empty. -/
def nonempty (k : Option ℕ) : Test (Option ℕ) := ⟨k, fun _ top => top.isSome⟩

/-- Takes the run of digits `b` off the register, and counts them on the scratch stack. -/
def strip (r : ℕ) (b : Bool) : Program (Option ℕ) :=
  whileDo ⟨some r, fun _ top => top == some b⟩ (change r .pop ⨾ change none (.push false))

/-- Puts as many digits `b` on the register as the scratch stack says. -/
def refill (r : ℕ) (b : Bool) : Program (Option ℕ) := whileDo (nonempty none) (change none .pop ⨾ change r (.push b))

/-- Flips the run of digits `b` and the digit after it. If there is no such digit, `resize` changes the length of the run. -/
def carry (r : ℕ) (b : Bool) (resize : StackOp) : Program (Option ℕ) :=
  strip r b ⨾ ifElse (nonempty r) (change r .pop ⨾ change r (.push b)) (change none resize) ⨾ refill r !b

/-- Adds one to a register. -/
def increment (r : ℕ) : Program (Option ℕ) := carry r true (.push false)

/-- Subtracts one from a register that is not zero. -/
def decrement (r : ℕ) : Program (Option ℕ) := carry r false .pop

/-! ## Their runs -/

/-- The state `s`, with the digits `l` in the register `r` and the digits `scratch` on the scratch stack. -/
def State.working (s : State (Option ℕ)) (r : ℕ) (l scratch : List Bool) : State (Option ℕ) :=
  { s with stack := update (update s.stack none scratch) (some r) l }

section
variable {x l scratch : List Bool} {h r j : ℕ} {b : Bool} {s : State (Option ℕ)} (hs : s.head ≤ x.length + 1)
include hs

theorem runs_change_register (op : StackOp) (low : (op.apply l).length ≤ h) :
    Runs x h (change r op) (s.working r l scratch) (s.working r (op.apply l) scratch) := by
  have next : (s.working r l scratch).act x { stack := some r, op } = s.working r (op.apply l) scratch := by
    simp [State.act, State.working, Move.offset, hs]
  exact next ▸ .act (by simpa [State.working] using low)

theorem runs_change_scratch (op : StackOp) (low : (op.apply scratch).length ≤ h) :
    Runs x h (change none op) (s.working r l scratch) (s.working r l (op.apply scratch)) := by
  have next : (s.working r l scratch).act x { stack := none, op } = s.working r l (op.apply scratch) := by
    simp [State.act, State.working, Move.offset, hs, update_comm (Option.some_ne_none r)]
  exact next ▸ .act (by simpa [State.working] using low)

theorem runs_strip (ends : l.head? ≠ some b) (j i : ℕ) (low : j + i + l.length ≤ h) :
    Runs x h (strip r b) (s.working r (replicate j b ++ l) (replicate i false)) (s.working r l (replicate (j + i) false)) := by
  induction j generalizing i with
  | zero => rw [Nat.zero_add]; exact .done (by simpa [State.test, State.working] using ends)
  | succ j ih =>
    rw [Nat.add_right_comm]
    refine .again (by simp [State.test, State.working, replicate_succ])
      (.seq (runs_change_register hs .pop ?_) (runs_change_scratch hs (.push false) ?_)) (ih (i + 1) (by omega))
    all_goals simp [StackOp.apply]; omega

theorem runs_refill (j : ℕ) (l : List Bool) (low : j + l.length ≤ h) :
    Runs x h (refill r b) (s.working r l (replicate j false)) (s.working r (replicate j b ++ l) []) := by
  induction j generalizing l with
  | zero => exact .done rfl
  | succ j ih =>
    rw [replicate_succ' (a := b), append_assoc]
    refine .again rfl (.seq (runs_change_scratch hs .pop ?_) (runs_change_register hs (.push b) ?_)) (ih (b :: l) ?_)
    all_goals simp [StackOp.apply]; omega

theorem runs_carry_inside (resize : StackOp) (low : j + (l.length + 1) ≤ h) :
    Runs x h (carry r b resize) (s.working r (replicate j b ++ (!b) :: l) []) (s.working r (replicate j (!b) ++ b :: l) []) :=
  have low' : l.length + 1 ≤ h := by omega
  .seq (runs_strip hs (by simp) j 0 low) <| .seq
    (.yes (by simp [State.test, State.working, nonempty])
      (.seq (runs_change_register hs .pop (Nat.le_of_succ_le low')) (runs_change_register hs (.push b) low')))
    (runs_refill hs j _ low)

theorem runs_carry_out {resize : StackOp} {j' : ℕ} (resized : resize.apply (replicate j false) = replicate j' false) (low : j ≤ h)
    (low' : j' ≤ h) :
    Runs x h (carry r b resize) (s.working r (replicate j b ++ []) []) (s.working r (replicate j' (!b) ++ []) []) :=
  .seq (runs_strip hs (by simp) j 0 low) <| .seq
    (.no (by simp [State.test, State.working, nonempty]) (runs_change_scratch hs resize (by simpa [resized] using low')))
    (by rw [Nat.add_zero, resized]; exact runs_refill hs j' [] low')

/-- The two programs lead back and forth between the digits of a number and those of the next. -/
theorem runs_increment_decrement (low : (nextDigits l).length ≤ h) :
    Runs x h (increment r) (s.working r l []) (s.working r (nextDigits l) []) ∧
      Runs x h (decrement r) (s.working r (nextDigits l) []) (s.working r l []) := by
  obtain ⟨j, ⟨rfl, after⟩ | ⟨rest, rfl, after⟩⟩ := nextDigits_cases l
  all_goals rw [after] at low ⊢; simp only [length_append, length_replicate, length_nil, length_cons] at low
  · exact ⟨runs_carry_out hs rfl (by omega) low, runs_carry_out hs rfl low (by omega)⟩
  · exact ⟨runs_carry_inside hs _ low, runs_carry_inside hs _ low⟩

end

/-! ## Registers -/

/-- The state in which the input head is at `p` and the registers hold the numbers `reg`. -/
def registers (p : ℕ) (reg : ℕ → ℕ) (output : List Bool) : State (Option ℕ) :=
  ⟨p, fun k => k.elim [] fun r => digits (reg r), output⟩

variable {x output : List Bool} {h p r v : ℕ} {reg : ℕ → ℕ}

theorem registers_update : registers p (update reg r v) output = (registers p reg output).working r (digits v) [] := by
  refine State.ext rfl (funext fun k => ?_) rfl
  cases k <;> simp [registers, State.working, update_apply, apply_ite digits]

theorem runs_increment (hp : p ≤ x.length + 1) (small : reg r + 1 < 2 ^ h) :
    Runs x h (increment r) (registers p reg output) (registers p (update reg r (reg r + 1)) output) := by
  have run :=
    (runs_increment_decrement (s := registers p reg output) (r := r) (l := digits (reg r)) hp (length_digits_le small)).1
  rw [← registers_update, update_eq_self] at run
  rwa [registers_update]

theorem runs_decrement (hp : p ≤ x.length + 1) (small : v + 1 < 2 ^ h) :
    Runs x h (decrement r) (registers p (update reg r (v + 1)) output) (registers p (update reg r v) output) := by
  rw [registers_update, registers_update]
  exact (runs_increment_decrement (s := registers p reg output) hp (length_digits_le small)).2

theorem test_nonempty : (registers p reg output).test x (nonempty r) = decide (reg r ≠ 0) := isSome_head?_digits _

end MonotoneMatching.Program
