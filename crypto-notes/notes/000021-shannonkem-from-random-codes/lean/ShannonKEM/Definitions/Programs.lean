import ShannonKEM.Definitions.Bits
import Shared.Probability.Definitions
/-!
# Programs

Attackers and decoding algorithms are both *programs*: fixed sequences of two-input gates, memory
accesses and queries. Coins and advice may be built in.
-/
noncomputable section
namespace ShannonKEM.KEM

/-- Concatenation. -/
scoped infixr:60 " ⧺ " => Sum.elim

/-- The queries that a program may make. -/
structure Interface where
  /-- The kinds of query. -/
  Kind : Type
  /-- The positions of a query of each kind. -/
  Query : Kind → Type
  /-- The positions of its answer. -/
  Answer : Kind → Type
  /-- What it costs. -/
  cost : Kind → ℕ

/-- One function for each kind of query. -/
abbrev Interface.Oracles (I : Interface) : Type := ∀ k, Bits (I.Query k) → Bits (I.Answer k)

/-- One step of a program whose wires are named by `W`. -/
inductive Step (I : Interface) (W : Type)
  /-- Any Boolean function of two wires. -/
  | gate (op : Bit → Bit → Bit) (a b result : W)
  /-- Read a word from one of the memories, at the address that some wires hold. -/
  | load (memory : List ℕ) (address : List W) {n : ℕ} (word : Fin n → W)
  /-- Write a word. -/
  | store (memory : List ℕ) (address word : List W)
  /-- Make a query. -/
  | ask (k : I.Kind) (query : I.Query k → W) (answer : I.Answer k ↪ W)

/-- The values on the wires, and the words in the memories. Missing bits of a word read as 0. -/
structure State (W : Type) where
  wires : Bits W
  memory : List ℕ × List Bit → List Bit

variable {I : Interface} {W ι In Out : Type}

/-- Put the string `x` on the wires `w`. -/
def State.write (s : State W) (w : ι → W) (x : Bits ι) : State W :=
  { s with wires := Function.extend w x s.wires }

/-- What a step does. -/
def Step.run (O : I.Oracles) (s : State W) : Step I W → State W
  | .gate op a b result => s.write (fun () => result) fun () => op (s.wires a) (s.wires b)
  | .load m address word => s.write word fun i => (s.memory (m, address.map s.wires)).getD i 0
  | .store m address word =>
    { s with memory := Function.update s.memory (m, address.map s.wires) (word.map s.wires) }
  | .ask k query answer => s.write answer (O k (s.wires ∘ query))

/-- A gate costs 1, and an access costs 1 more than the length of its address and its word. -/
def Step.cost : Step I W → ℕ
  | .gate .. => 1
  | .load _ address (n := n) _ => address.length + n + 1
  | .store _ address word => address.length + word.length + 1
  | .ask k .. => I.cost k

/-- A program starts with its input on some wires, zeros on the others, and empty memories. -/
def State.start (x : Bits In) : State (In ⊕ W) := ⟨x ⧺ 0, fun _ => []⟩

/-- A classical program with the input bits `In` and the output bits `Out`. -/
structure ClassicalProgram (I : Interface) (In Out : Type) where
  Wire : Type
  steps : List (Step I (In ⊕ Wire))
  output : Out → In ⊕ Wire

def ClassicalProgram.run (M : ClassicalProgram I In Out) (O : I.Oracles) (x : Bits In) : Bits Out :=
  (M.steps.foldl (Step.run O) (.start x)).wires ∘ M.output

def ClassicalProgram.cost (M : ClassicalProgram I In Out) : ℕ := (M.steps.map Step.cost).sum

/-- The interface of a program that makes no queries. -/
abbrev noQueries : Interface := ⟨Empty, fun _ => Empty, fun _ => Empty, fun _ => 0⟩

/-- The function that such a program computes. -/
def ClassicalProgram.eval (M : ClassicalProgram noQueries In Out) : Bits In → Bits Out :=
  M.run fun _ => id

/-- A circuit is a program that consists of gates. -/
structure Circuit (In Out : Type) extends ClassicalProgram noQueries In Out where
  gates_only : ∀ s ∈ steps, ∃ op a b result, s = .gate op a b result

end ShannonKEM.KEM
