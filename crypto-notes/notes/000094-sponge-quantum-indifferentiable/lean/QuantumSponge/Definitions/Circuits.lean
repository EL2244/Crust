import QuantumSponge.Definitions.Model
import Shared.Quantum.Definitions.Circuits
import Shared.Complexity.Definitions.Bits

/-! # Counting gates

Circuits consist of arbitrary one- and two-qubit gates on fixed qubits, and of queries. There is no quantum random-access memory.
Only their size is measured, and not the time that it takes to write them down. -/

noncomputable section
namespace QuantumSponge
open Matrix Shared.Quantum
variable {K N ι κ : Type} {F : N → Type} {b : ℕ}

/-! ## The oracles as gates -/

def Word.toQubits (s : Word b) : Fin b → Bool := fun i => s i = 1

def Word.ofQubits (x : Fin b → Bool) : Word b := fun i => if x i then 1 else 0

/-- The qubits of a permutation query: the direction and the input, then the response. -/
abbrev PermutationQubits (b : ℕ) : Type := Option (Fin b) ⊕ Fin b

/-- A basis state of a permutation query, on these qubits. -/
def permutationCode (x : (Bool × Word b) × Word b) : PermutationQubits b → Bool :=
  Sum.elim (fun i => i.elim x.1.1 x.1.2.toQubits) x.2.toQubits

/-- The gate that adds φ(x) or φ⁻¹(x) to the response. There is only one kind, hence the index `Unit`. -/
def permutationGate (φ : Equiv.Perm (Word b)) (_ : Unit) : Op (PermutationQubits b → Bool) :=
  xorOracle fun x => (bothWays φ (x none, Word.ofQubits (x ∘ some))).toQubits

/-- The qubits of a hash query of width `w`: a message `M` of at most `w` bits, written as M10…0, then the response. -/
abbrev HashQubits (w : ℕ) : Type := Fin (w + 1) ⊕ Fin w

/-- Removes the last 1 and the zeros after it. A string of zeros gives the empty message. -/
def unpad (s : List Bit) : List Bit := (s.rdropWhile (· = 0)).dropLast

/-- The hash gate of width `w` adds the first `w` bits of a hash of `d` bits to the response. -/
def hashGate (d : ℕ∞) (H : Hash (List Bit)) (w : ℕ) : Op (HashQubits w → Bool) :=
  xorOracle fun x i => i.val < d ∧ H (unpad (List.ofFn (Word.ofQubits x)), i) = 1

/-- A family of hash functions has such gates for each of its members. -/
def familyGate (d : ι → ℕ∞) (H : Hash (ι × List Bit)) (a : ι × ℕ) : Op (HashQubits a.2 → Bool) :=
  hashGate (d a.1) (fun x => H ((a.1, x.1), x.2)) a.2

/-! ## Circuits for an operator -/

/-- The number of gates, where a query counts as one gate for each of its qubits. -/
def gateCount [∀ a, Fintype (F a)] (C : QOracleCircuit (gatesOn 2) F ι) : ℕ :=
  (C.map fun | .gate _ => 1 | .query a _ => Fintype.card (F a)).sum

/-- The basis state with `x` on the qubits `wires` and zeros elsewhere. -/
def onQubits (wires : ι ↪ κ) (x : ι → Bool) : κ → Bool := Function.extend wires x fun _ => false

/-- One circuit applies `V k` exactly when it has the oracles `O k`. The basis states of the input and the output are written on
some of its qubits by `codeIn` and `codeOut`, and all other qubits start and end in |0⟩. -/
def HasCircuit {In Out : Type} [Fintype Out] [∀ a, Fintype (F a)] (O : K → ∀ a, Op (F a → Bool))
    (codeIn : In → ι → Bool) (codeOut : Out → κ → Bool) (V : K → Matrix Out In ℂ) (gates queries : ℕ) : Prop :=
  ∃ (n : ℕ) (C : QOracleCircuit (gatesOn 2) F (Fin n)) (input : ι ↪ Fin n) (output : κ ↪ Fin n),
    gateCount C ≤ gates ∧ C.queries ≤ queries ∧
    ∀ k, C.op (O k) * basisMap (onQubits input ∘ codeIn) = basisMap (onQubits output ∘ codeOut) * V k

/-- The memory of `S` after `t` calls can be written on `qubits t` qubits, in such a way that the next call is a circuit with at most
`gates t` gates, among them at most `queries` queries to the oracles `O`. -/
def Party.HasCircuits [∀ a, Fintype (F a)] (S : Party K ((Bool × Word b) × Word b)) (O : K → ∀ a, Op (F a → Bool))
    (queries : ℕ) (qubits gates : ℕ → ℕ) : Prop :=
  ∃ store : ∀ t, S.Memory t ↪ (Fin (qubits t) → Bool), ∀ t, HasCircuit O
    (fun x => Sum.elim (permutationCode x.1) (store t x.2)) (fun x => Sum.elim (permutationCode x.1) (store (t + 1) x.2))
    (fun k => S.call k t) (gates t) queries

/-- Õ(n), where `K` is both the hidden constant and the hidden exponent. -/
def quasilinear (K n : ℕ) : ℕ := K * n * Nat.log 2 n ^ K

/-- A Boolean circuit with `size` gates undoes the padding on the paths of `ℓ` blocks. If a path is the padded message `M` followed by
`j` blocks of zeros, it returns M10…0 and sets flag number `j`. On other paths it sets no flag. For `M` to fit into the output,
padding must not shorten it. -/
def Unpads {r : ℕ} (pad : List Bit → List (Word r)) (ℓ size : ℕ) : Prop :=
  ∃ f : (Fin ℓ → Word r) → Word (ℓ * r + 1) × Word ℓ, Complexity.HasCirc f size ∧
    ∀ p M (j : Fin ℓ), pad M ++ List.replicate j 0 = List.ofFn p ↔ unpad (List.ofFn (f p).1) = M ∧ (f p).2 j = 1

/-! ## Adversaries that are circuits -/

/-- An adversary that answers each message, on the qubits `ι`, by a circuit. Its own qubits start in |0⟩. -/
structure CircuitAdversary (ι : Type) (F : N → Type) : Type where
  qubits : ℕ
  circuits : List (QOracleCircuit (gatesOn 2) F (ι ⊕ Fin qubits))

namespace CircuitAdversary

def gates [∀ a, Fintype (F a)] (A : CircuitAdversary ι F) : ℕ := (A.circuits.map gateCount).sum

def queries (A : CircuitAdversary ι F) : ℕ := (A.circuits.map QOracleCircuit.queries).sum

/-- The adversary with the oracles `O k`. -/
@[reducible] def party [Fintype ι] [DecidableEq ι] (A : CircuitAdversary ι F) (O : K → ∀ a, Op (F a → Bool)) :
    Party K (ι → Bool) :=
  .fixed (fun _ : Fin A.qubits => false) fun k t =>
    (QOracleCircuit.op (A.circuits.getD t []) (O k)).submatrix (fun x => Sum.elim x.1 x.2) fun x => Sum.elim x.1 x.2

end CircuitAdversary

/-- An adversary with `T` queries to the permutation gives one that has a random oracle instead, through the gates `O`, and does about
as well in every game. It makes `queries` times as many queries, and has `overhead T` more gates. -/
def Composes {Msg : Type} [DecidableEq Msg] [∀ a, Fintype (F a)] (C : Mode (Equiv.Perm (Word b)) Msg)
    (O : Hash Msg → ∀ a, Op (F a → Bool)) (capacity queries : ℕ) (overhead : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (A : CircuitAdversary (Fin m) fun _ : Unit => PermutationQubits b),
    let T := A.queries
    ∃ B : CircuitAdversary (Fin m) F, B.queries ≤ queries * T ∧ B.gates ≤ A.gates + overhead T ∧
      ∀ q game, game.cost 0 C.cost ≤ q → WithinBounds capacity (T + q) (pReal C (A.party permutationGate) game)
        (∫ H, game.acceptance (B.party O) H (hashQuery C.length H) ∂randomOracle Msg)

end QuantumSponge
