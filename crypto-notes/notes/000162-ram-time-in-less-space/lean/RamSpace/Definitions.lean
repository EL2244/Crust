import Mathlib
import Shared.Complexity.Definitions.Classes
import Shared.Complexity.Definitions.WordMachine
import Shared.LinearAlgebra.Definitions.Growth

/-!
# The models

Turing machines, `DSPACE` and the programs of the textbook word RAM come from the shared library. A Turing machine has a
two-way read-only input, which does not count as space, and a write-only output. This file adds the machines of Section 3
of the paper.
-/

namespace RamSpace

open Complexity

/-! ## Turing machines -/

/-- The string `1ⁿ0`. -/
def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- The binary digits of `n`, preceded by their number. -/
def binary (n : ℕ) : List Bool := unary n.bits.length ++ n.bits

/-- On the input `x`, the Turing machine halts with the output `y` and stays within the space `s`. -/
def OutputsInSpace (T : TuringMachine) (x y : List Bool) (s : ℕ) : Prop :=
  (∃ time, T.Outputs x y time) ∧ T.UsesSpace x s

/-- The binary digits of `f n` can be computed in space `O(f n)` from every input of length `n`. -/
def SpaceConstructible (f : ℕ → ℕ) : Prop :=
  ∃ (T : TuringMachine) (c : ℕ), ∀ x, OutputsInSpace T x (f x.length).bits (c * f x.length + c)

/-- The space of the simulation, in bits: `t^(2/3) · w · log(tw)`. -/
noncomputable def spaceBound (t w : ℕ) : ℕ := ⌈(t : ℝ) ^ (2 / 3 : ℝ) * w * Real.logb 2 (t * w)⌉₊

/-! ## Machines with words of a fixed length -/

abbrev Word (w : ℕ) : Type := BitVec w

/-- The `w` bits of a word. The first is the least significant. -/
def wordBits {w : ℕ} (u : Word w) : List Bool := (List.range w).map u.getLsbD

/-- **Definition 3.1.** A `w`-bit machine. Its state is one word, and its memory has a word at each of `2 ^ w` addresses. -/
structure Machine (w : ℕ) where
  start : Word w
  /-- The initial content of each cell. -/
  init : Word w → Word w
  /-- The address that is read in a state. -/
  raddr : Word w → Word w
  /-- The next state, given the state and the word that was read. -/
  next : Word w → Word w → Word w
  /-- The address that is written on entering a state. -/
  waddr : Word w → Word w
  /-- The word that is written there. -/
  wdata : Word w → Word w

namespace Machine

variable {w : ℕ} (M : Machine w)

/-- The state and the memory after `i` steps. -/
def run : (i : ℕ) → Word w × (Word w → Word w)
  | 0 => (M.start, M.init)
  | i + 1 =>
    let (s, mem) := run i
    let s' := M.next s (mem (M.raddr s))
    (s', Function.update mem (M.waddr s') (M.wdata s'))

def state (i : ℕ) : Word w := (M.run i).1

def memory (i : ℕ) : Word w → Word w := (M.run i).2

/-- One of the states `s₁, …, sₜ` is halting, and the first such state has the output `b`. A state is halting if its first
bit is 1, and its output is its second bit. -/
def HaltsWith (b : Bool) (t : ℕ) : Prop :=
  ∃ i < t, (M.state (i + 1)).getLsbD 0 = true ∧ (∀ j < i, (M.state (j + 1)).getLsbD 0 = false) ∧
    (M.state (i + 1)).getLsbD 1 = b

/-- The answer to a query for the start state or for a value of one of the five maps. -/
def answer : Fin 6 → Word w → Word w → Word w
  | 0, _, _ => M.start
  | 1, u, _ => M.init u
  | 2, u, _ => M.raddr u
  | 3, u, v => M.next u v
  | 4, u, _ => M.waddr u
  | 5, u, _ => M.wdata u

/-- The answers to all queries, one after another. On a read-only tape this is an oracle for the machine. -/
def table : List Bool :=
  (List.finRange 6).flatMap fun k => (List.range (2 ^ w)).flatMap fun u => (List.range (2 ^ w)).flatMap fun v =>
    wordBits (M.answer k (.ofNat w u) (.ofNat w v))

end Machine

/-! ## Word RAMs with arbitrary operations -/

/-- A query as a string. -/
def query {w : ℕ} (k : Fin 6) (u v : Word w) : List Bool := unary w ++ unary k ++ wordBits u ++ wordBits v

/-- **Definition 3.3.** A word RAM has a `w(n)`-bit machine for each input `x` of length `n`. One Turing machine, which
sees a query and `x`, answers for all of them in space `O(w(n))`. -/
structure RAM where
  w : ℕ → ℕ
  two_le : ∀ n, 2 ≤ w n
  le_two_pow : ∀ n, n ≤ 2 ^ w n
  machine : (x : List Bool) → Machine (w x.length)
  uniform : ∃ (T : TuringMachine) (c : ℕ), ∀ x k u v,
    OutputsInSpace T (query k u v ++ x) (wordBits ((machine x).answer k u v)) (c * w x.length)

open Classical in
/-- The word RAM decides the language `K` in time `t(n)`. -/
def RAM.Decides (R : RAM) (K : Lang) (t : ℕ → ℕ) : Prop := ∀ x, (R.machine x).HaltsWith (decide (x ∈ K)) (t x.length)

/-! ## Programs for the textbook word RAM

A `WordRAM.Program` is a list of instructions, with indirect addressing and a fixed set of operations that includes
multiplication, division and shifts. Its input is a separate read-only array. -/

/-- The two usual ways to present a string of bits to a program. -/
inductive InputFormat
  /-- One bit in each word. -/
  | bitwise
  /-- The length of the string, and then `w` bits in each word, of which the first is the least significant. -/
  | packed

def InputFormat.words (w : ℕ) (x : List Bool) : InputFormat → List ℕ
  | bitwise => x.map Bool.toNat
  | packed => x.length :: (List.range (x.length ⌈/⌉ w)).map fun i => Nat.ofBits fun j : Fin w => x.getD (i * w + j) false

open Classical in
/-- With words of `w(n) ≥ log n` bits, the program halts within `t(n)` steps and prints 1 if its input is in `K` and 0 if
not. It is deterministic: its stream of random words is empty. -/
def ProgramDecides (p : WordRAM.Program) (format : InputFormat) (w : ℕ → ℕ) (K : Lang) (t : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ w n ∧ n ≤ 2 ^ w n) ∧
    ∀ x, p.Outputs (w x.length) (format.words (w x.length) x) [] [(decide (x ∈ K)).toNat] (t x.length)

end RamSpace
