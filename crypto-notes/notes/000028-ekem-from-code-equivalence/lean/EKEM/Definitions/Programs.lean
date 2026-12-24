import EKEM.Definitions.Strings
import Shared.Quantum.Definitions.Circuits

/-! # Programs and their steps (Section 11.1)

An algorithm is a program with quantum gates and classical memory, but no quantum random-access memory. It may be
non-uniform, and the number of its lines counts among its steps. Circuits would not do here, because the paper's
exponents count steps of a machine with jumps and memory.

The length of a program is its number of lines, as on a word RAM whose addresses have 1024 bits. The paper also charges
a final reset of the work space, which is left out here. -/

noncomputable section
namespace EKEM
open Matrix Shared.Quantum

variable {Query Line Array Qubit State : Type}

/-! ## Classical memory -/

/-- The classical memory consists of named arrays of bits. -/
abbrev Cell (Array : Type) : Type := Array × ℕ

abbrev Memory (Array : Type) : Type := Cell Array → Bool

/-- Consecutive cells of one array. -/
structure Register (Array : Type) where
  array : Array
  start : ℕ
  length : ℕ

def Register.read (r : Register Array) (M : Memory Array) : List Bool :=
  first r.length fun i => M (r.array, r.start + i)

/-- The address in a register. Only the first 1024 bits count. -/
def Register.address (r : Register Array) (M : Memory Array) : ℕ := number ((r.read M).take 1024)

open Classical in
def Register.write (r : Register Array) (x : ℕ → Bool) (M : Memory Array) : Memory Array := fun c =>
  if c.1 = r.array ∧ r.start ≤ c.2 ∧ c.2 < r.start + r.length then x (c.2 - r.start) else M c

/-! ## Programs -/

/-- An instruction. The type `Query` lists the kinds of query that a game offers besides the hash function. -/
inductive Instr (Query Line Array Qubit : Type) : Type
  /-- The three classical gates. The target is `c`. -/
  | not (c : Cell Array) | cnot (a c : Cell Array) | toffoli (a b c : Cell Array)
  /-- Read one bit of the input, which is a read-only array. -/
  | input (address : Register Array) (c : Cell Array)
  /-- Access to one bit of classical memory at a classical address. -/
  | load (array : Array) (address : Register Array) (c : Cell Array)
  | store (array : Array) (address : Register Array) (c : Cell Array)
  /-- Jump if the cell holds 1. -/
  | jump (c : Cell Array) (target : Option Line)
  /-- A random bit. -/
  | coin (c : Cell Array)
  /-- A NOT, CNOT, Toffoli or Hadamard gate on qubits. -/
  | gate (g : PlacedGate toffoliHadamard Qubit)
  | measure (q : Qubit) (c : Cell Array)
  /-- A classical hash query. -/
  | hash (question answer : Register Array)
  /-- A hash query in superposition, `|x, y⟩ ↦ |x, y ⊕ H x⟩`, with `a` qubits of input and `b` of output. The two
  lengths are classical. -/
  | superposedHash (a b : ℕ) (wires : Fin a ⊕ Fin b ↪ Qubit)
  /-- A classical query to the game. -/
  | ask (kind : Query) (question answer : Register Array)

/-- A program is a flowchart. It halts when it goes to the line `none`, and its result is then in the array `output`. -/
structure Program (Query : Type) : Type 1 where
  (Line Array Qubit : Type)
  [fintypeLine : Fintype Line]
  [fintypeQubit : Fintype Qubit]
  [decidableEqQubit : DecidableEq Qubit]
  instr : Line → Instr Query Line Array Qubit
  start : Option Line
  next : Line → Option Line
  output : Array

attribute [instance] Program.fintypeLine Program.fintypeQubit Program.decidableEqQubit

/-- A classical program has no qubits. -/
def Program.IsClassical (A : Program Query) : Prop := IsEmpty A.Qubit

/-! ## Running a program -/

open Classical Function in
/-- What an instruction does to the memory. The `outcome` is that of its coin, measurement or query, if it has one. -/
def Instr.effect (input outcome : ℕ → Bool) (M : Memory Array) : Instr Query Line Array Qubit → Memory Array
  | .not c => update M c (!M c)
  | .cnot a c => update M c (M c ^^ M a)
  | .toffoli a b c => update M c (M c ^^ (M a && M b))
  | .input r c => update M c (input (r.address M))
  | .load array r c => update M c (M (array, r.address M))
  | .store array r c => update M (array, r.address M) (M c)
  | .coin c | .measure _ c => update M c (outcome 0)
  | .hash _ answer | .ask _ _ answer => answer.write outcome M
  | .jump .. | .gate _ | .superposedHash .. => M

/-- The line that is executed after `l`. -/
def Program.after (A : Program Query) (l : A.Line) (M : Memory A.Array) : Option A.Line :=
  match A.instr l with
  | .jump c target => if M c then target else A.next l
  | _ => A.next l

/-- A game answers a query and changes its state, or else (`none`) stops the program, which then has no result. -/
abbrev Game (Query State : Type) : Type := Query → List Bool → State → Law (Option (List Bool × State))

/-- The probability that the program halts with a result in `E` after at most `t` more instructions, given the line, the
memory, the state of the game and the state `ψ` of the qubits. A measurement does not renormalize `ψ`, so the squared
length of `ψ` is the probability of the outcomes so far. -/
def Program.probFrom (A : Program Query) (H : Hash) (game : Game Query State) (input : ℕ → Bool)
    (E : (ℕ → Bool) → Prop) : (t : ℕ) → Option A.Line → Memory A.Array → State → Ket (A.Qubit → Bool) → ℝ
  | _, none, M, _, ψ => open Classical in if E fun i => M (A.output, i) then normSq ψ else 0
  | 0, some _, _, _, _ => 0
  | t + 1, some l, M, s, ψ =>
    let go (outcome : ℕ → Bool) := A.probFrom H game input E t (A.after l M) ((A.instr l).effect input outcome M)
    match A.instr l with
    | .coin _ => (∑ b, go (padded [b]) s ψ) / 2
    | .gate g => go (padded []) s (g.op *ᵥ ψ)
    | .measure q _ => ∑ b, go (padded [b]) s (proj (· q = b) *ᵥ ψ)
    | .hash question _ => go (H (question.read M)) s ψ
    | .superposedHash _ _ wires => go (padded []) s (onWires wires (xorOracle fun x j => H (.ofFn x) j) *ᵥ ψ)
    | .ask kind question _ => (game kind (question.read M) s).ex fun r => r.elim 0 fun r => go (padded r.1) r.2 ψ
    | _ => go (padded []) s ψ

/-- The probability that the program halts with a result in `E`. Memory and qubits start at 0. -/
def Program.probIn (A : Program Query) (H : Hash) (game : Game Query State) (s : State) (input : List Bool)
    (E : (ℕ → Bool) → Prop) : ℝ :=
  ⨆ t, A.probFrom H game (padded input) E t A.start (fun _ => false) s zeros

/-- The probability that the result of a program with no game begins with a string in `S`. -/
def Program.prob (A : Program Empty) (H : Hash) (input : List Bool) (S : Set (List Bool)) : ℝ :=
  A.probIn H (fun kind => kind.elim) () input fun result => ∃ x ∈ S, first x.length result = x

/-! ## Counting -/

/-- What the price of an instruction may depend on. Lengths are in bits. -/
inductive Operation
  | elementary
  | query (superposed : Bool) (question answer : ℕ)

def Instr.operation : Instr Query Line Array Qubit → Operation
  | .hash question answer | .ask _ question answer => .query false question.length answer.length
  | .superposedHash a b _ => .query true a b
  | _ => .elementary

/-- From the given line and memory, the program halts at a total price of at most `t`, whatever the outcomes of its
coins, measurements and queries. -/
inductive Program.HaltsWithin (A : Program Query) (price : Operation → ℕ) (input : ℕ → Bool) :
    Option A.Line → Memory A.Array → (t : ℕ) → Prop
  | halt {M t} : A.HaltsWithin price input none M t
  | step {l M t} : (∀ outcome, A.HaltsWithin price input (A.after l M) ((A.instr l).effect input outcome M) t) →
      A.HaltsWithin price input (some l) M (price (A.instr l).operation + t)

/-- The program costs at most `T` on every input. It pays for each line once as a part of its description, and again
whenever the line is executed. -/
def Program.CostsAtMost (A : Program Query) (price : Operation → ℕ) (T : ℕ) : Prop :=
  ∃ t, ∑ l, price (A.instr l).operation + t ≤ T ∧ ∀ input, A.HaltsWithin price input A.start (fun _ => false) t

/-- No question or answer is longer than `L` bits. -/
def Program.QueriesFit (A : Program Query) (L : ℕ) : Prop :=
  ∀ l s a b, (A.instr l).operation = .query s a b → a ≤ L ∧ b ≤ L

end EKEM
