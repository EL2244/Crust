import MatchingSDP.LogSpace.StackPrograms
import Shared.Complexity.Definitions.PolyTime

/-!
# From counter programs to stack programs

A counter program adds one, subtracts one, tests for zero, and prints. Each counter is kept in binary on a stack, so a
run with `T` increments needs stacks of height about `log₂ T` (`CounterProgram.exists_machine`).
-/

namespace MatchingSDP.LogSpace

open Complexity Function

/-- While-programs with a counter for each natural number. -/
inductive CounterProgram
  | skip
  | inc (k : ℕ)
  | dec (k : ℕ)
  | print (b : Bool)
  | seq (p q : CounterProgram)
  /-- Repeat `p` until counter `k` is zero. -/
  | loop (k : ℕ) (p : CounterProgram)

/-- `Runs p s s' w T`: the program takes the counters from `s` to `s'` with at most `T` increments, and prints `w`. -/
inductive CounterProgram.Runs : CounterProgram → (ℕ → ℕ) → (ℕ → ℕ) → List Bool → ℕ → Prop
  | skip {s} : Runs skip s s [] 0
  | inc {s} (k) : Runs (inc k) s (update s k (s k + 1)) [] 1
  | dec {s} (k) : Runs (dec k) s (update s k (s k - 1)) [] 0
  | print {s} (b) : Runs (print b) s s [b] 0
  | seq {p q s₁ s₂ s₃ w w' T T'} : Runs p s₁ s₂ w T → Runs q s₂ s₃ w' T' → Runs (seq p q) s₁ s₃ (w ++ w') (T + T')
  | done {k p s} : s k = 0 → Runs (loop k p) s s [] 0
  | again {k p s₁ s₂ s₃ w w' T T'} : s₁ k ≠ 0 → Runs p s₁ s₂ w T → Runs (loop k p) s₂ s₃ w' T' →
      Runs (loop k p) s₁ s₃ (w ++ w') (T + T')
  | mono {p s s' w T T'} : Runs p s s' w T → T ≤ T' → Runs p s s' w T'

/-! ## The input -/

/-- A number is coded in unary, as `1010…100`. -/
theorem encode_succ (n : ℕ) : encode (n + 1) = true :: false :: encode n := rfl

theorem length_encode (n : ℕ) : (encode n).length = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [encode_succ, List.length_cons, ih]; omega

theorem getElem?_encode {n j : ℕ} (le : j ≤ n) : (encode n)[2 * j]? = some (decide (j < n)) := by
  induction j generalizing n with
  | zero => cases n <;> rfl
  | succ j ih =>
    obtain _ | n := n
    · omega
    · simpa [encode_succ, Nat.mul_succ] using ih (Nat.le_of_succ_le_succ le)

/-! ## Binary counters on stacks -/

theorem bits_eq_nil {n : ℕ} : n.bits = [] ↔ n = 0 := by
  rw [← List.length_eq_zero_iff, Nat.size_eq_bits_len, Nat.size_eq_zero]

theorem length_bits_le {n h : ℕ} (lt : n < 2 ^ h) : n.bits.length ≤ h := n.size_eq_bits_len ▸ Nat.size_le.2 lt

/-- A digit 0 is written only below other digits. -/
def pushZero (top : Option Bool) : StackOp := if top.isSome then .push false else .keep

/-- Adding one turns a run of ones into zeros, and the digit after it into a one. -/
theorem bits_succ (n : ℕ) : ∃ j r, n.bits = List.replicate j true ++ (pushZero r.head?).apply r ∧
    (n + 1).bits = List.replicate j false ++ true :: r := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · refine ⟨0, m.bits, ?_, m.bit1_bits⟩
    by_cases zero : m = 0 <;> simp [zero, pushZero, StackOp.apply, bits_eq_nil]
  · obtain ⟨j, r, before, after⟩ := ih m (by omega)
    refine ⟨j + 1, r, ?_, ((m + 1).bit0_bits m.succ_ne_zero).trans ?_⟩ <;> simp [before, after, List.replicate_succ]

namespace StackProgram

variable {x o r : List Bool} {h i j k l : ℕ} {s : ℕ → List Bool} {b c : Bool}

/-- Take the run of bits `b` off the top of stack `k`, and put as many bits `c` on stack `l`. -/
def moveRun (k l : ℕ) (b c : Bool) : StackProgram :=
  loop k (fun _ top => top = some b) (seq (change k fun _ => .pop) (change l fun _ => .push c))

theorem runs_moveRun (ne : k ≠ l) (hk : s k = List.replicate j b ++ r) (hr : r.head? ≠ some b)
    (low : j + r.length ≤ h) (low' : j + (s l).length ≤ h) :
    Runs x h (moveRun k l b c) ⟨i, s, o⟩ ⟨i, update (update s k r) l (List.replicate j c ++ s l), o⟩ := by
  induction j generalizing s with
  | zero =>
    rw [show update (update s k r) l (List.replicate 0 c ++ s l) = s by grind]
    exact .done (by simpa [hk] using hr)
  | succ j ih =>
    rw [List.replicate_succ] at hk
    have rest := ih (s := update (update s k (List.replicate j b ++ r)) l (c :: s l)) (by grind) (by omega) (by grind)
    refine .again (by simp [hk]) (.seq (.change rfl ?_) (.change rfl ?_)) ?_
    · simp [hk, StackOp.apply]; omega
    · simp [StackOp.apply, ne.symm]; omega
    · convert rest using 2
      · rfl
      · simp [hk, StackOp.apply, ne.symm]
      · rw [List.replicate_succ']; grind

/-- Flip the run of bits `b` on top of stack `k`, and replace the next bit as `op` says. Stack 0 is for scratch work. -/
def ripple (k : ℕ) (b : Bool) (op : Option Bool → StackOp) : StackProgram :=
  seq (moveRun k 0 b true) <| seq (change k fun _ => .pop) <| seq (change k op) (moveRun 0 k true (!b))

theorem runs_ripple {op : Option Bool → StackOp} {new : List Bool} (ne : k ≠ 0) (scratch : s 0 = [])
    (before : s k = List.replicate j b ++ r) (hr : r.head? ≠ some b)
    (after : new = List.replicate j (!b) ++ (op r.tail.head?).apply r.tail)
    (low : (s k).length ≤ h) (low' : new.length ≤ h) :
    Runs x h (ripple k b op) ⟨i, s, o⟩ ⟨i, update s k new, o⟩ := by
  refine .seq (runs_moveRun ne before hr (by grind) (by grind)) <|
    .seq (.change (s' := update (update s k r.tail) 0 (List.replicate j true)) ?_ (by grind)) <|
    .seq (.change (s' := update (update s k ((op r.tail.head?).apply r.tail)) 0 (List.replicate j true)) ?_ ?_) ?_
  · grind [StackOp.apply]
  · grind
  · grind
  · convert runs_moveRun (j := j) (r := []) ne.symm _ _ _ _ using 2 <;> grind

end StackProgram

namespace CounterProgram

/-- The stacks that stand for the counters `s`. Counter `k` is on stack `k + 1`. -/
def stored (s : ℕ → ℕ) : ℕ → List Bool
  | 0 => []
  | k + 1 => (s k).bits

theorem stored_update (s : ℕ → ℕ) (k n : ℕ) : stored (update s k n) = update (stored s) (k + 1) n.bits := by
  funext l
  cases l <;> grind [stored]

/-- The stack program that keeps the counters in binary. -/
def compile : CounterProgram → StackProgram
  | skip => .change 0 fun _ => .keep
  | inc k => .ripple (k + 1) true fun _ => .push true
  | dec k => .ripple (k + 1) false pushZero
  | print b => .print b
  | seq p q => .seq p.compile q.compile
  | loop k p => .loop (k + 1) (fun _ top => top.isSome) p.compile

variable {p : CounterProgram} {s s' : ℕ → ℕ} {x w : List Bool} {T h i : ℕ}

theorem Runs.le (run : Runs p s s' w T) (k : ℕ) : s' k ≤ s k + T := by
  induction run <;> grind

theorem Runs.compile (run : Runs p s s' w T) (small : ∀ k, s k + T < 2 ^ h) (o : List Bool) :
    p.compile.Runs x h ⟨i, stored s, o⟩ ⟨i, stored s', o ++ w⟩ := by
  induction run generalizing o with
  | skip => rw [List.append_nil]; exact .change (by simp [StackOp.apply]) (Nat.zero_le _)
  | @inc s k =>
    obtain ⟨j, r, before, after⟩ := bits_succ (s k)
    rw [List.append_nil, stored_update]
    refine StackProgram.runs_ripple k.succ_ne_zero rfl before ?_ ?_
      (length_bits_le (Nat.lt_of_succ_lt (small k))) (length_bits_le (small k)) <;>
      cases r <;> simp [after, pushZero, StackOp.apply]
  | @dec s k =>
    have low := length_bits_le (small k)
    have low' := length_bits_le (Nat.sub_lt_of_lt (b := 1) (small k))
    rw [List.append_nil, stored_update]
    by_cases zero : s k = 0
    · exact StackProgram.runs_ripple (j := 0) (r := []) k.succ_ne_zero rfl (bits_eq_nil.2 zero) (by simp)
        (bits_eq_nil.2 (by omega)) low low'
    · obtain ⟨j, r, after, before⟩ := bits_succ (s k - 1)
      rw [Nat.sub_one_add_one zero] at before
      exact StackProgram.runs_ripple k.succ_ne_zero rfl before (by simp) after low low'
  | print => exact .print
  | seq first _ ih₁ ih₂ =>
    rw [← List.append_assoc]
    exact .seq (ih₁ (by grind) _) (ih₂ (by have := first.le; grind) _)
  | done zero => rw [List.append_nil]; exact .done (by simpa [stored, bits_eq_nil] using zero)
  | again pos first _ ih₁ ih₂ =>
    rw [← List.append_assoc]
    exact .again (by simpa [stored, bits_eq_nil] using pos) (ih₁ (by grind) _) (ih₂ (by have := first.le; grind) _)
  | mono _ le ih => exact ih (by grind) o

/-! ## Reading the input -/

/-- Counter 0 holds `n`, and the others are empty. -/
def start (n : ℕ) : ℕ → ℕ := update (fun _ => 0) 0 n

/-- Count the input into counter 0. -/
def readInput : StackProgram :=
  .loop 0 (fun input _ => input = some true) (.seq .advance <| .seq .advance (inc 0).compile)

theorem runs_readInput {n : ℕ} (small : n < 2 ^ h) {j : ℕ} (le : j ≤ n) :
    readInput.Runs (encode n) h ⟨2 * j + 1, stored (start j), []⟩ ⟨2 * n + 1, stored (start n), []⟩ := by
  have length := length_encode n
  induction le using Nat.decreasingInduction with
  | self => exact .done (by simp [TuringMachine.inputCell, getElem?_encode])
  | of_succ j lt ih =>
    refine .again (by simp [TuringMachine.inputCell, getElem?_encode lt.le, lt])
      (.seq (.advance (by omega)) <| .seq (.advance (by omega)) ?_) ih
    simpa [start, Nat.mul_succ] using (Runs.inc (s := start j) 0).compile (by unfold start; grind) []

/-- A Turing machine that is given `n` prints what the program prints when started with `n` in counter 0. If the run has
`T` increments, the machine needs only the space to write `n + T` in binary. -/
theorem exists_machine (p : CounterProgram) : ∃ M : TuringMachine, ∀ n s w T h,
    Runs p (start n) s w T → n + T < 2 ^ h → ∃ t, M.Outputs (encode n) w t ∧ M.UsesSpace (encode n) h := by
  obtain ⟨M, hM⟩ := (readInput.seq p.compile).exists_machine
  refine ⟨M, fun n s w T h run small => hM _ _ ⟨2 * n + 1, stored s, w⟩ ?_⟩
  rw [show (fun _ => []) = stored (start 0) by funext k; cases k <;> simp [stored, start, bits_eq_nil]]
  exact .seq (runs_readInput (by omega) n.zero_le) (run.compile (by unfold start; grind) [])

end CounterProgram

end MatchingSDP.LogSpace
