import MonotoneMatching.LogSpace.BinaryCounter

/-!
# Programs on registers

Everything here is built from adding and subtracting one: moving and copying numbers, reading the input, loops, and printing.
Between these subroutines the input head rests on the first cell. A number below `2 ^ h` fits on a stack of height `h`.
-/

namespace MonotoneMatching.Program

open Complexity Function
open TuringMachine (inputCell)

variable {x output : List Bool} {h p r t : ℕ} {reg reg' reg'' : ℕ → ℕ} {c d : Program (Option ℕ)}

/-! ## Moving the head and printing -/

/-- Moves the input head. -/
def shift (move : Move) : Program (Option ℕ) := act { stack := none, move }

/-- Does nothing. -/
def skip : Program (Option ℕ) := shift .stay

/-- Prints a fixed word. -/
def print : List Bool → Program (Option ℕ)
  | [] => skip
  | b :: word => act { stack := none, print := b } ⨾ print word

theorem runs_shift {move : Move} {p' : ℕ} (eq : p' = min (p + move.offset).toNat (x.length + 1)) :
    Runs x h (shift move) (registers p reg output) (registers p' reg output) := by
  have run := Runs.act (x := x) (a := { stack := none, move }) (s := registers p reg output) (Nat.zero_le h)
  simpa only [State.act, StackOp.apply, update_eq_self, Option.toList_none, List.append_nil, eq] using! run

theorem runs_skip (hp : p ≤ x.length + 1) : Runs x h skip (registers p reg output) (registers p reg output) :=
  runs_shift (by simp only [Move.offset]; omega)

theorem runs_print (word : List Bool) : Runs x h (print word) (registers 1 reg output) (registers 1 reg (output ++ word)) := by
  induction word generalizing output with
  | nil => rw [List.append_nil]; exact runs_skip (by omega)
  | cons b word ih =>
    have next : (registers 1 reg output).act x { stack := none, print := b } = registers 1 reg (output ++ [b]) :=
      State.ext (by simp [State.act, registers, Move.offset]) (update_eq_self ..) rfl
    rw [List.append_cons]
    exact .seq (.act (Nat.zero_le h)) (next ▸ ih)

/-! ## Counting down -/

/-- Counts a register down to zero, and runs the body each time. -/
def times (r : ℕ) (body : Program (Option ℕ)) : Program (Option ℕ) := whileDo (nonempty r) (decrement r ⨾ body)

/-- After `i` rounds the head is at `p i`, the other registers hold `reg i`, and the output is `output i`. -/
theorem runs_times (n : ℕ) (p : ℕ → ℕ) (reg : ℕ → ℕ → ℕ) (output : ℕ → List Bool) (small : n < 2 ^ h)
    (hp : ∀ i, p i ≤ x.length + 1) (round : ∀ i < n, ∀ v, Runs x h c (registers (p i) (update (reg i) r v) (output i))
      (registers (p (i + 1)) (update (reg (i + 1)) r v) (output (i + 1)))) :
    Runs x h (times r c) (registers (p 0) (update (reg 0) r n) (output 0)) (registers (p n) (update (reg n) r 0) (output n)) := by
  induction n generalizing p reg output with
  | zero => exact .done (by simp [test_nonempty])
  | succ n ih =>
    exact .again (by simp [test_nonempty]) (.seq (runs_decrement (hp 0) small) (round 0 n.succ_pos n))
      (ih (fun i => p (i + 1)) (fun i => reg (i + 1)) (fun i => output (i + 1)) (by omega) (fun _ => hp _)
        fun i hi => round (i + 1) (by omega))

/-- The program changes the registers from `reg` to `reg'`, and does nothing else. -/
def Changes (x : List Bool) (h : ℕ) (c : Program (Option ℕ)) (reg reg' : ℕ → ℕ) : Prop :=
  ∀ output, Runs x h c (registers 1 reg output) (registers 1 reg' output)

theorem Changes.seq (first : Changes x h c reg reg') (second : Changes x h d reg' reg'') : Changes x h (c ⨾ d) reg reg'' :=
  fun output => (first output).seq (second output)

theorem Changes.congr (run : Changes x h c reg reg') (eq : ∀ r, reg' r = reg'' r) : Changes x h c reg reg'' := funext eq ▸ run

theorem changes_increment (small : reg r + 1 < 2 ^ h) : Changes x h (increment r) reg (update reg r (reg r + 1)) :=
  fun _ => runs_increment (by omega) small

theorem changes_times (n : ℕ) (after : ℕ → ℕ → ℕ) (small : n < 2 ^ h) (start : ∀ r', reg r' = update (after 0) r n r')
    (round : ∀ i < n, ∀ v, Changes x h c (update (after i) r v) (update (after (i + 1)) r v)) :
    Changes x h (times r c) reg (update (after n) r 0) := fun output => by
  rw [funext start]
  exact runs_times n (fun _ => 1) after (fun _ => output) small (by simp) fun i hi v => round i hi v output

/-- Settles a claim about the contents of registers after some updates. -/
macro "bookkeeping" : tactic => `(tactic| (intros; simp only [update_apply] <;> grind -funext (ematch := 0) only))

/-! ## Moving numbers -/

/-- Sets a register to zero. -/
def clear (r : ℕ) : Program (Option ℕ) := times r skip

/-- Moves the number in `r` to the register `t`, which is zero. -/
def move (r t : ℕ) : Program (Option ℕ) := times r (increment t)

/-- Copies the number in `r` to the register `t`, where `t` and `t + 1` are zero. -/
def copy (r t : ℕ) : Program (Option ℕ) := times r (increment t ⨾ increment (t + 1)) ⨾ move (t + 1) r

theorem changes_clear (small : reg r < 2 ^ h) : Changes x h (clear r) reg (update reg r 0) :=
  changes_times (reg r) (fun _ => reg) small (by simp) fun _ _ _ _ => runs_skip (by omega)

theorem changes_move (ne : r ≠ t) (zero : reg t = 0) (small : reg r < 2 ^ h) :
    Changes x h (move r t) reg (update (update reg t (reg r)) r 0) := by
  refine (changes_times (reg r) (update reg t) small ?_ fun i hi v => (changes_increment ?_).congr ?_).congr ?_ <;> bookkeeping

theorem changes_copy (lt : r < t) (zero : reg t = 0) (zero' : reg (t + 1) = 0) (small : reg r < 2 ^ h) :
    Changes x h (copy r t) reg (update reg t (reg r)) := by
  refine ((changes_times (reg r) (fun i => update (update reg t i) (t + 1) i) small ?_ fun i hi v =>
    ((changes_increment ?_).seq (changes_increment ?_)).congr ?_).seq (changes_move (by omega) ?_ ?_)).congr ?_ <;> bookkeeping

/-! ## Reading the input -/

/-- The test whether the head is on a bit of the input, and not at one of its ends. -/
def onInput : Test (Option ℕ) := ⟨none, fun cell _ => cell.isSome⟩

/-- Returns the head to the first cell. -/
def rewind : Program (Option ℕ) := shift .left ⨾ whileDo onInput (shift .left) ⨾ shift .right

/-- Puts the length of the input into the register `t`, which is zero. -/
def readLength (t : ℕ) : Program (Option ℕ) := whileDo onInput (increment t ⨾ shift .right) ⨾ rewind

/-- Replaces the position in the register `t` by the bit of the input at that position. -/
def readBit (t : ℕ) : Program (Option ℕ) :=
  times t (shift .right) ⨾ ifElse ⟨none, fun cell _ => cell == some true⟩ (increment t) skip ⨾ rewind

theorem test_onInput : (registers (p + 1) reg output).test x onInput = decide (p < x.length) := by
  by_cases inside : p < x.length <;> simp [State.test, registers, onInput, inputCell, inside]

theorem runs_rewind (hp : p ≤ x.length) : Runs x h rewind (registers (p + 1) reg output) (registers 1 reg output) := by
  have back : Runs x h (whileDo onInput (shift .left)) (registers p reg output) (registers 0 reg output) := by
    induction p with
    | zero => exact .done rfl
    | succ p ih => exact .again (by simpa [test_onInput]) (runs_shift (by simp only [Move.offset]; omega)) (ih (by omega))
  refine .seq (runs_shift ?_) (.seq back (runs_shift ?_)) <;> simp only [Move.offset] <;> omega

theorem changes_readLength (zero : reg t = 0) (small : x.length < 2 ^ h) :
    Changes x h (readLength t) reg (update reg t x.length) := fun output => by
  have scan (left i : ℕ) (total : i + left = x.length) : Runs x h (whileDo onInput (increment t ⨾ shift .right))
      (registers (i + 1) (update reg t i) output) (registers (x.length + 1) (update reg t x.length) output) := by
    induction left generalizing i with
    | zero => obtain rfl : i = x.length := total; exact .done (by simp [test_onInput])
    | succ left ih =>
      refine .again (by simp [test_onInput]; omega) (.seq (runs_increment (by omega) (by simp; omega)) ?_) (ih (i + 1) (by omega))
      rw [update_self, update_idem]
      exact runs_shift (by simp only [Move.offset]; omega)
  have := (scan x.length 0 (Nat.zero_add _)).seq (runs_rewind le_rfl)
  rwa [show update reg t 0 = reg by rw [← zero, update_eq_self]] at this

theorem changes_readBit (small : reg t < 2 ^ h) (one : 1 < 2 ^ h) :
    Changes x h (readBit t) reg (update reg t (if x[reg t]? = some true then 1 else 0)) := fun output => by
  have seek := runs_times (x := x) (r := t) (c := shift .right) (reg t) (fun i => min i x.length + 1) (fun _ => reg)
    (fun _ => output) small (by simp) fun _ _ _ => runs_shift (by simp only [Move.offset]; omega)
  have cell : x[min (reg t) x.length]? = x[reg t]? := by
    obtain le | le := le_total (reg t) x.length <;> simp [le]
  simp only [update_eq_self, Nat.zero_min] at seek
  refine .seq seek (.seq ?_ (runs_rewind (min_le_right (reg t) _)))
  split_ifs with bit
  · refine .yes (by simpa [State.test, registers, inputCell, cell] using bit) ?_
    simpa using runs_increment (x := x) (p := min (reg t) x.length + 1) (reg := update reg t 0) (r := t) (by simp)
      (by rwa [update_self])
  · exact .no (by simpa [State.test, registers, inputCell, cell] using bit) (runs_skip (by simp))

/-! ## Loops -/

/-- A loop whose value is in the register `t`. The register `t + 1` counts the rounds that are left and `t + 2` those that are
done, and the step puts the next value into `t + 3`. -/
def forLoop (t : ℕ) (step : Program (Option ℕ)) : Program (Option ℕ) :=
  times (t + 1) (step ⨾ clear t ⨾ move (t + 3) t ⨾ increment (t + 2)) ⨾ clear (t + 2)

theorem changes_forLoop (σ : ℕ → ℕ) (n : ℕ) (free : ∀ r, t ≤ r → reg r = 0) (small : n < 2 ^ h) (values : ∀ i ≤ n, σ i < 2 ^ h)
    (step : ∀ i < n, ∀ v, ∀ now, now = update (update (update reg t (σ i)) (t + 2) i) (t + 1) v →
      Changes x h c now (update now (t + 3) (σ (i + 1)))) :
    Changes x h (forLoop t c) (update (update reg t (σ 0)) (t + 1) n) (update reg t (σ n)) := by
  have : reg (t + 1) = 0 ∧ reg (t + 2) = 0 ∧ reg (t + 3) = 0 := by simp [free]
  refine ((changes_times n (fun i => update (update reg t (σ i)) (t + 2) i) small (by bookkeeping) fun i hi v => ?_).seq
    (changes_clear (by bookkeeping))).congr (by bookkeeping)
  have := values i hi.le
  have := values (i + 1) hi
  refine ((step i hi v _ rfl).seq ((changes_clear ?_).seq ((changes_move (by omega) ?_ ?_).seq (changes_increment ?_)))).congr ?_
  all_goals bookkeeping

/-- Prints one word for each number below that in the register `0`. The test finds the number in the register `1`, and puts
into the register `2` the bit that selects the word. -/
def printLoop (test : Program (Option ℕ)) (word : Bool → List Bool) : Program (Option ℕ) :=
  times 0 (test ⨾ ifElse (nonempty (some 2)) (print (word true)) (print (word false)) ⨾ clear 2 ⨾ increment 1)

theorem runs_printLoop (word : Bool → List Bool) (bit : ℕ → Bool) (n : ℕ) (small : n < 2 ^ h)
    (test : ∀ i < n, ∀ v, ∀ now, now = update (update (fun _ => 0) 1 i) 0 v → Changes x h c now (update now 2 (bit i).toNat)) :
    ∃ reg, Runs x h (printLoop c word) (registers 1 (update (fun _ => 0) 0 n) [])
      (registers 1 reg ((List.range n).flatMap fun i => word (bit i))) := by
  refine ⟨update (update (fun _ => 0) 1 n) 0 0, ?_⟩
  rw [show update (fun _ : ℕ => 0) 0 n = update (update (fun _ => 0) 1 0) 0 n by rw [update_eq_self 1 fun _ => 0]]
  refine runs_times n (fun _ => 1) (update (fun _ => 0) 1) (fun m => (List.range m).flatMap fun i => word (bit i)) small (by simp)
    fun i hi v => ?_
  have := (bit i).toNat_le
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  have advance : Changes x h (clear 2 ⨾ increment 1) (update (update (update (fun _ => 0) 1 i) 0 v) 2 (bit i).toNat)
      (update (update (fun _ => 0) 1 (i + 1)) 0 v) := by
    refine ((changes_clear ?_).seq (changes_increment ?_)).congr ?_ <;> bookkeeping
  refine .seq (test i hi v _ rfl _) (.seq ?_ (advance _))
  cases bit i
  · exact .no (by simp [test_nonempty]) (runs_print _)
  · exact .yes (by simp [test_nonempty]) (runs_print _)

end MonotoneMatching.Program
