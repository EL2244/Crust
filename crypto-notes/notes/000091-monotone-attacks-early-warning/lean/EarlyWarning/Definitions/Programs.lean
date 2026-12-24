import Shared.Probability.Definitions

/-!
# Running time (Section 5.1)

The paper says: "A step is a multiplication and addition in `𝔽_q`, or a comparable operation on machine words. The length of the
program counts towards the running time, and a query to a random oracle is charged at least the time needed to simulate it with a table."

A program here is an ordinary imperative program, with a read-only input, registers, tables, branches and loops. One step
multiplies and adds modulo a number of 16 bits, or draws a random number of 16 bits. The paper leaves open which other
operations on words of 64 bits are comparable, and so does this file: they form a set `ops`, and the theorems hold for every
such set. (The word RAM of the shared library would not do: it has no oracles, and cannot multiply in the field or draw a field
element in one step.)
-/

noncomputable section
namespace EarlyWarning

/-! ## Data -/

/-- A type whose values are kept in a fixed number of words. -/
class Words (α : Type) where
  /-- The names of these words. -/
  Place : Type
  [places : Fintype Place]
  write : α → Place → ℕ
  read : (Place → ℕ) → α

attribute [instance_reducible, instance] Words.places
open Words (Place write)

/-- The number of words in a value. -/
def size (α : Type) [Words α] : ℕ := Fintype.card (Place α)

variable {α β ι κ : Type} [Words α] [Words β] {m : ℕ}

/-- A residue, an index or a bit takes one word. A word that is out of range is reduced when it is read. -/
instance : Words (ZMod m) := ⟨Unit, fun x _ => x.val, fun w => w ()⟩
instance [NeZero m] : Words (Fin m) := ⟨Unit, fun x _ => x.val, fun w => Fin.ofNat m (w ())⟩
instance : Words Bool := ⟨Unit, fun b _ => b.toNat, fun w => w () % 2 = 1⟩

/-- Pairs, vectors and matrices consist of the words of their entries. -/
instance : Words (α × β) :=
  ⟨Place α ⊕ Place β, fun x => Sum.elim (write x.1) (write x.2), fun w => (Words.read (w ∘ .inl), Words.read (w ∘ .inr))⟩
instance [Fintype ι] : Words (ι → α) := ⟨ι × Place α, fun x p => write (x p.1) p.2, fun w i => Words.read fun p => w (i, p)⟩
instance [Fintype ι] [Fintype κ] : Words (Matrix ι κ α) := inferInstanceAs (Words (ι → κ → α))

/-- The oracles that a program may query. -/
structure Interface where
  Name : Type
  (Query Answer : Name → Type)
  [queryWords : ∀ o, Words (Query o)]
  [answerWords : ∀ o, Words (Answer o)]

attribute [instance] Interface.queryWords Interface.answerWords

/-- A function for each name. -/
abbrev Interface.Oracles (I : Interface) : Type := ∀ o, I.Query o → I.Answer o

/-- The interface of a program that makes no queries. -/
abbrev noOracles : Interface := ⟨Empty, fun _ => Bool, fun _ => Bool⟩

/-! ## Programs

The words of the input are named by `In`, and the registers and tables by `V`. -/

abbrev Modulus := {m : ℕ // 0 < m ∧ m ≤ 2 ^ 16}

inductive Operand (In V : Type)
  | const (c : Fin (2 ^ 16))
  | input (i : In)
  | register (v : V)

inductive Instruction (ops : Set (ℕ → ℕ → ℕ)) (I : Interface) (In V : Type)
  /-- `d := (a * b + c) % m` -/
  | mulAdd (m : Modulus) (a b c : Operand In V) (d : V)
  /-- `d := f a b`, cut down to a word of 64 bits -/
  | op (f : ops) (a b : Operand In V) (d : V)
  /-- `d :=` a uniform number below `m` -/
  | draw (m : Modulus) (d : V)
  /-- `table[address] := entry`. The address and the entry may have several words. -/
  | store (table : V) (address entry : List (Operand In V))
  /-- `d := table[address]` -/
  | load (table : V) (address : List (Operand In V)) {n : ℕ} (d : Fin n ↪ V)
  /-- `d :=` the answer of the oracle `o` to the query -/
  | ask (o : I.Name) (query : Place (I.Query o) → Operand In V) (d : Place (I.Answer o) ↪ V)

/-- A program is a list of commands. A condition holds if its word is not zero. -/
inductive Command (ops : Set (ℕ → ℕ → ℕ)) (I : Interface) (In V : Type)
  | instruction (i : Instruction ops I In V)
  | ifThenElse (condition : Operand In V) (yes no : List (Command ops I In V))
  | whileDo (condition : Operand In V) (body : List (Command ops I In V))

structure State (V : Type) where
  register : V → ℕ
  /-- The entry of each table at each address. Missing words of an entry are read as zero. -/
  table : V × List ℕ → List ℕ

variable {ops : Set (ℕ → ℕ → ℕ)} {I : Interface} {In V : Type}

/-- At the start all registers are zero and all tables are empty. -/
def State.start : State V := ⟨fun _ => 0, fun _ => []⟩

/-- Put the words `w` into the registers `d`. -/
def State.assign (s : State V) (d : ι → V) (w : ι → ℕ) : State V := { s with register := Function.extend d w s.register }

/-- Put the word `w` into the register `d`. -/
def State.set (s : State V) (d : V) (w : ℕ) : State V := s.assign (fun _ : Unit => d) fun _ => w

def Operand.value (x : In → ℕ) (s : State V) : Operand In V → ℕ
  | .const c => c
  | .input i => x i
  | .register v => s.register v

open Classical in
/-- The effect of an instruction, when the oracles are `O` and the input is `x`. -/
def Instruction.run (O : I.Oracles) (x : In → ℕ) (s : State V) : Instruction ops I In V → Law (State V)
  | .mulAdd m a b c d => .pure (s.set d ((a.value x s * b.value x s + c.value x s) % m))
  | .op f a b d => .pure (s.set d (f.1 (a.value x s) (b.value x s) % 2 ^ 64))
  | .draw m d => (unifOn (Finset.range m) (Finset.nonempty_range_iff.2 m.2.1.ne')).map (s.set d)
  | .store table address entry =>
    .pure { s with table := Function.update s.table (table, address.map (·.value x s)) (entry.map (·.value x s)) }
  | .load table address d => .pure (s.assign d fun i => (s.table (table, address.map (·.value x s))).getD i 0)
  | .ask o query d => .pure (s.assign d (write (O o (Words.read fun p => (query p).value x s))))

/-- An access to a table takes a further step for each word of the address and the entry. The charge for a query is enough to
look it up in a table, and to draw and store an answer if it is new. -/
def Instruction.steps : Instruction ops I In V → ℕ
  | .mulAdd .. | .op .. | .draw .. => 1
  | .store _ address entry => address.length + entry.length + 1
  | .load _ address (n := n) _ => address.length + n + 1
  | .ask o .. => 3 * (size (I.Query o) + size (I.Answer o)) + 5

mutual
/-- In the length of a program, each instruction counts as much as it does when it is executed. -/
def programLength : List (Command ops I In V) → ℕ
  | [] => 0
  | c :: rest => c.length + programLength rest

def Command.length : Command ops I In V → ℕ
  | .instruction i => i.steps
  | .ifThenElse _ yes no => programLength yes + programLength no + 1
  | .whileDo _ body => programLength body + 1
end

/-- `Runs O x program s T μ`: from the state `s`, the program halts within `T` steps whatever it draws, and its final state has the
distribution `μ`. -/
inductive Runs (O : I.Oracles) (x : In → ℕ) : List (Command ops I In V) → State V → ℕ → Law (State V) → Prop
  | halt {s T} : Runs O x [] s T (.pure s)
  | instruction {i rest s T} {μ : State V → Law (State V)} : (∀ s' ∈ (i.run O x s).support, Runs O x rest s' T (μ s')) →
    Runs O x (.instruction i :: rest) s (T + i.steps) ((i.run O x s).bind μ)
  | ifThenElse {c yes no rest s T μ} : Runs O x (if c.value x s ≠ 0 then yes ++ rest else no ++ rest) s T μ →
    Runs O x (.ifThenElse c yes no :: rest) s (T + 1) μ
  | whileDo {c body rest s T μ} : Runs O x (if c.value x s ≠ 0 then body ++ .whileDo c body :: rest else rest) s T μ →
    Runs O x (.whileDo c body :: rest) s (T + 1) μ

/-! ## The running time of a randomized algorithm -/

variable (ops I) in
/-- The randomized algorithm `A`, which has access to oracles, has running time `T`. That is, some program computes it, and the
program's worst-case number of steps plus its length is at most `T`. The length includes the list of its outputs. -/
def RunsWithOracles (A : I.Oracles → α → Law β) (T : ℝ) : Prop :=
  ∃ (V : Type) (program : List (Command ops I (Place α) V)) (output : Place β → Operand (Place α) V) (steps : ℕ),
    (steps + programLength program + size β : ℕ) ≤ T ∧
    ∀ O x, ∃ μ, Runs O (write x) program .start steps μ ∧
      A O x = μ.map fun s => Words.read fun p => (output p).value (write x) s

variable (ops) in
/-- The randomized algorithm `A` has running time `T`. -/
def RunsIn (A : α → Law β) (T : ℝ) : Prop := RunsWithOracles ops noOracles (fun _ => A) T

end EarlyWarning
