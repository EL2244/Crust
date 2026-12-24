import Mathlib
import Shared.Complexity.Definitions.WordMachine

/-!
# Linear time on random-access machines

The word RAM is the `Machine` of the shared library: a program, and a constant that says how many times `⌊log n⌋ + 1` bits make a
word. It guesses a word by drawing it from a stream `r`. Here we say what it means for such a machine to decide or accept a language
(Section 4 of the paper), and define Grandjean's machines and classes (Definition 8.1).

The library's machine reads its input from a separate array and prints its answer, where the paper's finds its input in memory and
has instructions to accept and reject. The library's also has a remainder, and compares and branches in two instructions. The paper's
machine is in `Definitions/InMemory.lean`, and it has the same classes.
-/

noncomputable section

namespace RamLinearTime

open Complexity.WordRAM (Machine)

/-- `log* n`: how many times the binary logarithm must be applied to `n` for the result to be at most 1. -/
def logStar (n : ℕ) : ℕ := sInf {k | (Real.logb 2)^[k] n ≤ 1}

/-- An input of length `n ≥ 2` is a sequence of `n` integers less than `n`. -/
structure Input where
  entries : List ℕ
  two_le : 2 ≤ entries.length
  small : ∀ a ∈ entries, a < entries.length

abbrev Input.length (x : Input) : ℕ := x.entries.length

/-- A language is a set of inputs. Its alphabet grows with the length, so this is not Mathlib's `Language α`. -/
abbrev Language := Set Input

/-! ## Word RAMs -/

open Classical in
/-- A word RAM accepts by halting with the output `[1]`, and rejects by halting with the output `[0]`. -/
def verdict (yes : Prop) : List ℕ := [if yes then 1 else 0]

/-- The strings of `m` numbers less than `W`. -/
def strings (W m : ℕ) : Set (List ℕ) := {y | y.length = m ∧ ∀ a ∈ y, a < W}

/-- Run deterministically, `M` decides `L` in time `T`. -/
def Decides (M : Machine) (L : Language) (T : ℕ → ℕ) : Prop :=
  ∀ x : Input, M.Outputs x.entries (verdict (x ∈ L)) (T x.length)

/-- Run nondeterministically, `M` accepts `L` in time `T`: every computation halts in that time, and the inputs in `L` are those
on which some computation accepts. -/
def Accepts (M : Machine) (L : Language) (T : ℕ → ℕ) : Prop :=
  ∀ x : Input, M.HaltsWithin x.entries (T x.length) ∧
    (x ∈ L ↔ ∃ guesses, M.program.Outputs (M.wordLength x.entries) x.entries guesses [1] (T x.length))

/-- The languages that a deterministic word RAM decides in time `O(T(n))`. -/
def DTIME (T : ℕ → ℕ) : Set Language := {L | ∃ (M : Machine) (K : ℕ), Decides M L fun n => K * T n}

/-- The languages that a nondeterministic word RAM accepts in time `O(T(n))`. -/
def NTIME (T : ℕ → ℕ) : Set Language := {L | ∃ (M : Machine) (K : ℕ), Accepts M L fun n => K * T n}

/-- Some deterministic word RAM decides `L` in time `o(n √(log* n))`. -/
def Easy (L : Language) : Prop :=
  ∃ (M : Machine) (T : ℕ → ℕ), Decides M L T ∧ (fun n => (T n : ℝ)) =o[Filter.atTop] fun n : ℕ => n * √(logStar n)

/-! ## Grandjean's machines, which only add -/

namespace AdditionRAM

/-- An instruction. Here `d`, `a` and `b` are names of registers. -/
inductive Instr
  /-- `d := c` -/
  | const (d c : ℕ)
  /-- `d := a + b` -/
  | add (d a b : ℕ)
  /-- `d := memory[a]` -/
  | load (d a : ℕ)
  /-- `memory[a] := b` -/
  | store (a b : ℕ)
  /-- Go to the instruction with the number `target` if `a = b`. -/
  | branch (a b target : ℕ)
  /-- `d :=` any natural number. -/
  | guess (d : ℕ)
  | accept
  | reject

abbrev Program := List Instr

structure Config where
  /-- The number of the next instruction. -/
  pc : ℕ
  reg : ℕ → ℕ
  mem : ℕ → ℕ

/-- Write `v` to the register `d` and go to the next instruction. -/
def Config.assign (c : Config) (d v : ℕ) : Config := { c with pc := c.pc + 1, reg := Function.update c.reg d v }

/-- The effect of an instruction. If it guesses, it guesses `g`. A machine that has accepted or rejected stays as it is. -/
def Instr.exec (g : ℕ) (c : Config) : Instr → Config
  | .const d v => c.assign d v
  | .add d a b => c.assign d (c.reg a + c.reg b)
  | .load d a => c.assign d (c.mem (c.reg a))
  | .store a b => { c with pc := c.pc + 1, mem := Function.update c.mem (c.reg a) (c.reg b) }
  | .branch a b target => { c with pc := if c.reg a = c.reg b then target else c.pc + 1 }
  | .guess d => c.assign d g
  | .accept | .reject => c

namespace Program

/-- The next instruction. To run past the end of the program is to reject. -/
def fetch (p : Program) (c : Config) : Instr := p.getD c.pc .reject

/-- The configuration after `t` steps on the input `x`, where a guess in step `i` gives `guesses i`. At the start register 0 holds
`n`, the first `n` cells hold `x`, and everything else is zero. -/
def run (p : Program) (x : Input) (guesses : ℕ → ℕ) : ℕ → Config
  | 0 => { pc := 0, reg := fun r => if r = 0 then x.length else 0, mem := fun i => x.entries.getD i 0 }
  | t + 1 => (p.fetch (p.run x guesses t)).exec (guesses t) (p.run x guesses t)

def Deterministic (p : Program) : Prop := ∀ d, .guess d ∉ p

/-- The computation accepts, after any number of steps. -/
def Accepts (p : Program) (x : Input) (guesses : ℕ → ℕ) : Prop := ∃ t, p.fetch (p.run x guesses t) = .accept

/-- The computation is `K`-bounded: it halts within `K n` steps, and all the numbers in it are at most `K n`. -/
def Bounded (p : Program) (K : ℕ) (x : Input) (guesses : ℕ → ℕ) : Prop :=
  p.fetch (p.run x guesses (K * x.length)) ∈ [.accept, .reject] ∧
    ∀ t i, (p.run x guesses t).reg i ≤ K * x.length ∧ (p.run x guesses t).mem i ≤ K * x.length

end Program

/-- What a machine that has halted leaves as its output: register 0 holds the length, and the first cells hold the entries. -/
def Config.output (c : Config) : List ℕ := (List.range (c.reg 0)).map c.mem

end AdditionRAM

/-- Decided by a deterministic addition RAM whose computations are `K`-bounded. (It makes no use of the guesses, which we set to 0.) -/
def DLIN : Set Language :=
  {L | ∃ (p : AdditionRAM.Program) (K : ℕ), p.Deterministic ∧ ∀ x, p.Bounded K x 0 ∧ (x ∈ L ↔ p.Accepts x 0)}

/-- A nondeterministic addition RAM accepts each input in `L` by a `K`-bounded computation, and accepts no other input. -/
def NLIN : Set Language :=
  {L | ∃ (p : AdditionRAM.Program) (K : ℕ), ∀ x,
    (x ∈ L → ∃ guesses, p.Bounded K x guesses ∧ p.Accepts x guesses) ∧ ∀ guesses, p.Accepts x guesses → x ∈ L}

/-- A many-one reduction from `L` to `L'` is computed by a deterministic addition RAM whose computations are `K`-bounded. -/
def LinearlyReduces (L L' : Language) : Prop :=
  ∃ (p : AdditionRAM.Program) (K : ℕ), p.Deterministic ∧ ∀ x, p.Bounded K x 0 ∧
    ∃ x' : Input, (p.run x 0 (K * x.length)).output = x'.entries ∧ (x ∈ L ↔ x' ∈ L')

def NLINHard (L' : Language) : Prop := ∀ L ∈ NLIN, LinearlyReduces L L'

/-! ## Two variants (Remark 8.3) -/

/-- A many-one reduction from `L` to `L'` is printed by a deterministic word RAM in time `O(n)`. -/
def ReducesOnWordRAM (L L' : Language) : Prop :=
  ∃ (M : Machine) (K : ℕ), ∀ x : Input, ∃ x' : Input, M.Outputs x.entries x'.entries (K * x.length) ∧ (x ∈ L ↔ x' ∈ L')

/-- As `NLIN`, but guesses are `O(n)` and every computation is `K`-bounded. -/
def StrictNLIN : Set Language :=
  {L | ∃ (p : AdditionRAM.Program) (G K : ℕ), ∀ x, (∀ guesses, (∀ i, guesses i ≤ G * x.length) → p.Bounded K x guesses) ∧
    (x ∈ L ↔ ∃ guesses, (∀ i, guesses i ≤ G * x.length) ∧ p.Accepts x guesses)}

/-! ## The reduction of incompletely specified automata -/

/-- A finite automaton of which only some transitions `(state, letter, next state)` are given. -/
structure IncompleteDFA where
  (states letters start : ℕ)
  accepting : List ℕ
  transitions : List (ℕ × ℕ × ℕ)

/-- The other transitions can be filled in so that the automaton is equivalent to one with `k` states (or fewer, since states
may be unreachable). This is false if the given transitions conflict, or if they or the start are out of range. -/
def IncompleteDFA.ReducesTo (I : IncompleteDFA) (k : ℕ) : Prop :=
  ∃ (A : DFA (Fin I.letters) (Fin I.states)) (B : DFA (Fin I.letters) (Fin k)), A.accepts = B.accepts ∧
    A.start.val = I.start ∧ (∀ q, q ∈ A.accept ↔ q.val ∈ I.accepting) ∧
    ∀ e ∈ I.transitions, ∃ q a, e = (q.val, a.val, (A.step q a).val)

/-- One number to a word. The size of the alphabet is part of the input, and only the given transitions are listed. -/
def IncompleteDFA.code (I : IncompleteDFA) : List ℕ :=
  [I.states, I.letters, I.start, I.accepting.length] ++ I.accepting ++ I.transitions.flatMap fun e => [e.1, e.2.1, e.2.2]

/-- The problem that Grandjean studied. An input that is not a number followed by a code is not in the language. As in every input,
all the numbers are less than the length. -/
def AutomatonReduction : Language := {x | ∃ (I : IncompleteDFA) (k : ℕ), x.entries = k :: I.code ∧ I.ReducesTo k}

end RamLinearTime
