import TwoWeak.Definitions.Groups
import Shared.Quantum.Definitions.Circuits
import Shared.Quantum.Definitions.Queries

/-!
# Access models, and distinguishers of bounded size

These are the notions of Section 7 and Definitions 8.1 and 8.2, at one block length.
-/

noncomputable section
namespace TwoWeak
open Equiv Matrix MeasureTheory Shared.Quantum

/-! ## Access models -/

/-- An access model says how a circuit may query an element of `G`, and what a uniform element is. -/
structure Access (Name G : Type) : Type where
  /-- The number of qubits on which the oracle with a given name acts. -/
  arity : Name → ℕ
  /-- The oracles for an element. -/
  oracle : G → ∀ a, Op (Block (arity a))
  /-- The expected value of a function at a uniform element. -/
  mean : (G → ℝ) → ℝ

/-- The first `a` and the last `b` bits of a block. -/
abbrev halves {a b : ℕ} : Block (a + b) ≃ Block a × Block b := (Fin.appendEquiv a b).symm

/-- An operator on two registers, as a gate on the qubits of the first followed by those of the second. -/
def onQubits {a b : ℕ} (U : Op (Block a × Block b)) : Op (Block (a + b)) := U.submatrix halves halves

/-- A function is queried by |x, y⟩ ↦ |x, y + f x⟩. -/
@[reducible] def functionAccess (n ℓ : ℕ) : Access Unit (Block n → Block ℓ) where
  arity _ := n + ℓ
  oracle f _ := onQubits (standardOracle f)
  mean := (unif _).ex

/-- Forward-only access to a permutation: |x, y⟩ ↦ |x, y + π x⟩. -/
@[reducible] def forwardAccess (n : ℕ) : Access Unit (Perm (Block n)) where
  arity _ := n + n
  oracle π _ := onQubits (standardOracle π)
  mean := (unif _).ex

/-- Two-sided access to a permutation: the first qubit chooses between `π` and `π⁻¹`. -/
@[reducible] def twoSidedAccess (n : ℕ) : Access Unit (Perm (Block n)) where
  arity _ := n + 1 + n
  oracle π _ := onQubits (standardOracle fun z : Block (n + 1) => bothWays π (z 0, Fin.tail z))
  mean := (unif _).ex

inductive Sides
  | forwardOnly
  | twoSided

def permutationAccess : Sides → ∀ n, Access Unit (Perm (Block n))
  | .forwardOnly => forwardAccess
  | .twoSided => twoSidedAccess

/-- The four forms in which a unitary can be queried. -/
inductive Form
  | plain
  | inverse
  | conjugate
  | transpose

def Form.of {ι : Type} (U : Op ι) : Form → Op ι
  | .plain => U
  | .inverse => Uᴴ
  | .conjugate => U.map star
  | .transpose => Uᵀ

/-- The eight oracles for a unitary: each form, with no control qubit or with one. -/
structure UnitaryOracle : Type where
  form : Form
  controls : Fin 2

/-- Access to the oracles in `S`, and to no others. An oracle applies its form of `U` if all its control qubits are 1. -/
@[reducible] def unitaryAccess (S : Set UnitaryOracle) (n : ℕ) : Access S (Unitary n) where
  arity a := a.1.controls + n
  oracle U a := onQubits (controlled fun c : Block a.1.controls => if ∀ i, c i then a.1.form.of U.1 else 1)
  mean f := ∫ U, f U ∂haar (Unitary n)

/-! ## Whitening keys -/

/-- The function `x ↦ f (x + u)`. -/
def withOffset {n ℓ : ℕ} (u : Block n) (f : Block n → Block ℓ) : Block n → Block ℓ := fun x => f (x + u)

/-- The permutation `x ↦ u' + π (x + u)`. -/
def withOffsets {n : ℕ} (u u' : Block n) (π : Perm (Block n)) : Perm (Block n) := Equiv.addLeft u' * π * Equiv.addRight u

/-! ## Distinguishers -/

variable {Name G : Type}

/-- A circuit of arbitrary two-qubit gates and oracle gates, with no input and one output bit. Its qubits start in an
arbitrary state, the advice. Its `size` is the number of its gates and qubits. -/
structure AdvisedCircuit (arity : Name → ℕ) : Type
    extends OracleCircuitAlgorithm (gatesOn 2) (fun a => Fin (arity a)) Empty Unit where
  advice : Ket (Block ancillas)
  advice_isState : IsState advice

/-- The probability that the output bit is 1, with the oracles `O`. -/
def AdvisedCircuit.acceptance {arity : Name → ℕ} (D : AdvisedCircuit arity) (O : ∀ a, Op (Block (arity a))) : ℝ :=
  D.probWithAdvice D.advice O Empty.elim fun output => output () = true

namespace Access
variable (A : Access Name G)

/-- **Definition 8.1.** `p g` is the probability with which an `(s, Q)`-distinguisher accepts `g`. The distinguisher draws at
random a circuit of size at most `s` with at most `Q` oracle gates, and runs it. -/
def IsTest (s Q : ℕ) (p : G → ℝ) : Prop :=
  ∃ choice : Law (AdvisedCircuit A.arity), (∀ D ∈ choice.support, D.size ≤ s ∧ D.circuit.queries ≤ Q) ∧
    ∀ g, p g = choice.ex fun D => D.acceptance (A.oracle g)

/-- The advantage against `μ` of a distinguisher with the acceptance probability `p`. -/
def advantage (μ : Law G) (p : G → ℝ) : ℝ := |μ.ex p - A.mean p|

/-- `dev(p)`, half the mean absolute deviation of `p` at a uniform element. -/
def deviation (p : G → ℝ) : ℝ := A.mean fun g => max (p g - A.mean p) 0

/-- **Definition 8.2.** `μ` is `(s, Q, ε)`-pseudorandom. -/
def Pseudorandom (s Q : ℕ) (ε : ℝ) (μ : Law G) : Prop := ∀ p, A.IsTest s Q p → A.advantage μ p ≤ ε

/-- **Definition 8.2.** `μ` has circuit size `c`: each oracle of each member acts on at most `c` qubits, and is implemented
exactly by at most `c` two-qubit gates, with `c` ancillas that return to |0⟩. -/
def HasCircuitSize (c : ℕ) (μ : Law G) : Prop :=
  ∀ g ∈ μ.support, ∀ a, A.arity a ≤ c ∧
    ∃ C : QCircuit (gatesOn 2) (Fin (A.arity a) ⊕ Fin c), C.length ≤ c ∧ Implements C.op (A.oracle g a)

end Access

/-- Tessaro's bound for a cascade of `m` ciphers without whitening keys. -/
def cascadeBound (m : ℕ) (ε : ℝ) : ℝ := (m - (m - 1) * ε) * ε ^ m

end TwoWeak
