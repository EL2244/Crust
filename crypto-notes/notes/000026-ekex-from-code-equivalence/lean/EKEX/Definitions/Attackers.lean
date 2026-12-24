import EKEX.Definitions.Session
import Shared.Quantum.Definitions.Circuits

/-! # The eavesdropper and the assumption

Both are about non-uniform circuits, measured by their number of gates. A query to a random oracle counts as 2¹⁰ gates. -/

noncomputable section
namespace EKEX
open Complexity Matrix Shared.Quantum

/-- Any set of unitary gates on at most three qubits will do, finite or not, if it is closed under inverses and has the
Hadamard gate, diag(1, i) and the permutation gates. -/
structure GateSet : Type where
  gates : Set QGate
  small : gates ⊆ gatesOn 3
  inverse : ∀ g ∈ gates, ⟨g.arity, g.matrixᴴ⟩ ∈ gates
  hadamard : .hadamard ∈ gates
  phase : ⟨1, oneQubit 1 0 0 Complex.I⟩ ∈ gates
  permutation : ∀ n ≤ 3, ∀ f : Equiv.Perm (Fin n → Bool), ⟨n, basisMap f⟩ ∈ gates

/-! ## The assumption -/

/-- The inputs of the solver's random oracle. It has nothing to do with the instance, and serves only to simulate the hash
function. -/
abbrev LongInput : Type := Fin 1024 ⊕ Fin 1088

/-- A quantum circuit with a random oracle that reads two codes of length `N` and writes the table of a function on their
coordinates. -/
abbrev Solver (G : GateSet) (p : ℕ) [Modulus p] (N : ℕ) : Type :=
  OracleCircuitAlgorithm G.gates (fun _ : Unit => LongInput ⊕ Fin 1088)
    (Idx (Code p (Fin N) × Code p (Fin N))) (Idx (Fin N → Fin N))

namespace Solver
variable {G : GateSet} {p N : ℕ} [Modulus p] (A : Solver G p N)

def gates : ℕ := (A.circuit.map fun | .gate _ => 1 | .query _ _ => 2 ^ 10).sum

open Classical in
/-- The probability that, given a uniform self-orthogonal code of dimension `k` and a uniformly permuted copy, the solver
finds a permutation from the one to the other. -/
def success (k : ℕ) : ℝ :=
  letI := Fintype.ofFinite (Idx (Code p (Fin N) × Code p (Fin N)))
  (unif ((LongInput → Bool) → Block)).ex fun H =>
  (randomCode p (Fin N) k).ex fun X =>
  (unif (Equiv.Perm (Fin N))).ex fun π =>
    A.prob (fun _ => xorOracle H) (wiresOf (X, X.restrict π)) fun output =>
      ∃ π' : Equiv.Perm (Fin N), output = wiresOf (⇑π') ∧ X.restrict π' = X.restrict π

end Solver

/-- **Permutation code equivalence** at length `N` and dimension `k` takes more than `2 ^ P` gates. -/
def PCE (G : GateSet) (p : ℕ) [Modulus p] (N k P : ℕ) : Prop :=
  ∀ A : Solver G p N, A.gates ≤ 2 ^ P → A.success k < 1 / 2

/-! ## The real-or-random game

Eve reads the transcripts of `n` sessions. For each session she may ask once for the key. A request is two bits: the first
says whether she asks at all, and the second whether it is a Test (`true`) or a Reveal (`false`). -/

/-- What a Reveal or a Test of each session would return. -/
abbrev Keys (n : ℕ) : Type := Fin n → Bool → Option Key

namespace Keys
variable {n : ℕ} (keys : Keys n) (j : Fin n) (request : Fin 2 → Bool)

/-- The answer to a request: one bit that says whether a key is returned, and the 512 bits of the key. -/
def answer : Option (Fin 512) → Bool :=
  match if request 0 then keys j (request 1) else none with
  | none => fun _ => false
  | some key => fun i => i.elim true key

/-- After Eve has asked, the session returns nothing more. -/
def after : Keys n := if request 0 then Function.update keys j fun _ => none else keys

end Keys

/-- All that the game needs of Eve: the probability that she outputs 1, given the hash function, her input and the keys. -/
abbrev Strategy (In : Type) (n : ℕ) : Type := Hash → In → Keys n → ℝ

namespace Implementation
variable {P : Protocol} (I : Implementation P) {n : ℕ} (eve : Strategy (Fin n → I.Transcript) n)

/-- A Reveal returns Bob's key. A Test returns it in the real game, and an independent string in the random game.
Nothing is returned if Bob aborted. -/
def game (real : Bool) : ℝ :=
  (unif Hash).ex fun H =>
  (unif (Fin n → Seed × Seed)).ex fun seeds =>
  (unif (Fin n → Key)).ex fun random =>
    eve H (fun j => (I.session H (seeds j)).transcript) fun j test =>
      (I.session H (seeds j)).bobKey.map fun key => if test && !real then random j else key

def advantage : ℝ := |I.game eve true - I.game eve false|

end Implementation

/-! ## Eve as a circuit -/

/-- A circuit with steps of the kind `Step`. Each wire starts with some bit of the input, or with 0. -/
structure Eve (Step : Type → Type) (In : Type) [Bits In] : Type where
  wires : ℕ
  input : Fin wires → Option (Idx In)
  steps : List (Step (Fin wires))
  output : Fin wires

variable {G : GateSet} {n : ℕ} {In W : Type} [Bits In]

def Eve.start {Step : Type → Type} (E : Eve Step In) (x : In) : Fin E.wires → Bool :=
  fun w => (E.input w).elim false (wiresOf x)

/-- A gate, a query to the hash function in superposition, or a request for the key of a fixed session. -/
inductive QuantumStep (G : GateSet) (n : ℕ) (W : Type) : Type
  | gate (g : PlacedGate G.gates W)
  | hash (wires : Fin 1088 ⊕ Fin 1088 ↪ W)
  | key (session : Fin n) (wires : Fin 2 ⊕ Option (Fin 512) ↪ W)

def QuantumStep.cost : QuantumStep G n W → ℕ
  | .gate _ => 1
  | .hash _ => 2 ^ 10
  | .key _ _ => 2 ^ 11

/-- The probability that the qubit `out` is 1 after these steps. A request is measured, so we sum over its values. -/
def QuantumStep.run [Fintype W] [DecidableEq W] (H : Hash) (out : W) :
    List (QuantumStep G n W) → Keys n → Ket (W → Bool) → ℝ
  | [], _, ψ => outcomeProb ψ fun z => z out
  | .gate g :: rest, keys, ψ => run H out rest keys (g.op *ᵥ ψ)
  | .hash w :: rest, keys, ψ => run H out rest keys (onWires w (xorOracle H) *ᵥ ψ)
  | .key j w :: rest, keys, ψ => ∑ request : Fin 2 → Bool,
      run H out rest (keys.after j request)
        (onWires w (xorOracle (keys.answer j)) *ᵥ (proj (fun z => ∀ i, z (w (.inl i)) = request i) *ᵥ ψ))

abbrev QuantumEve (G : GateSet) (In : Type) [Bits In] (n : ℕ) : Type := Eve (QuantumStep G n) In

def QuantumEve.gates (E : QuantumEve G In n) : ℕ := (E.steps.map QuantumStep.cost).sum

def QuantumEve.strategy (E : QuantumEve G In n) : Strategy In n :=
  fun H x keys => QuantumStep.run H E.output E.steps keys (ket (E.start x))

/-- A Boolean gate with two inputs, a query or a request. Each reads any wires and overwrites its target. -/
inductive ClassicalStep (n : ℕ) (W : Type) : Type
  | gate (f : Bool → Bool → Bool) (a b target : W)
  | hash (source : Fin 1088 → W) (target : Fin 1088 ↪ W)
  | key (session : Fin n) (source : Fin 2 → W) (target : Option (Fin 512) ↪ W)

def ClassicalStep.cost : ClassicalStep n W → ℕ
  | .gate .. => 1
  | .hash .. => 2 ^ 10
  | .key .. => 2 ^ 11

def ClassicalStep.run [DecidableEq W] (H : Hash) : List (ClassicalStep n W) → Keys n → (W → Bool) → W → Bool
  | [], _, z => z
  | .gate f a b target :: rest, keys, z => run H rest keys (Function.update z target (f (z a) (z b)))
  | .hash source target :: rest, keys, z => run H rest keys (Function.extend target (H (z ∘ source)) z)
  | .key j source target :: rest, keys, z =>
      run H rest (keys.after j (z ∘ source)) (Function.extend target (keys.answer j (z ∘ source)) z)

/-- Coins would not help her, since the best ones can be wired in. -/
abbrev ClassicalEve (In : Type) [Bits In] (n : ℕ) : Type := Eve (ClassicalStep n) In

def ClassicalEve.gates (E : ClassicalEve In n) : ℕ := (E.steps.map ClassicalStep.cost).sum

def ClassicalEve.strategy (E : ClassicalEve In n) : Strategy In n :=
  fun H x keys => if ClassicalStep.run H E.steps keys (E.start x) E.output then 1 else 0

end EKEX
