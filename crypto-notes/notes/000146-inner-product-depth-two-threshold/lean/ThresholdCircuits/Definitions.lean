import Shared.Complexity.Definitions.Circuit
import Shared.LinearAlgebra.Definitions.Growth
import Shared.Probability.Definitions

/-!
# Definitions

The first three sections are all that the lower bounds mention. The last one, on networks in the plane, is needed only
to state the theorem on crossings from which they are derived.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

/-! ## Inner product -/

/-- The strings of `n` bits. -/
abbrev Bits (n : ℕ) : Type := Fin n → Bool

/-- The inner product of two strings, modulo 2. -/
def innerProduct {n : ℕ} (x y : Bits n) : Bool := #{i | x i && y i} % 2 = 1

/-- The Walsh–Hadamard matrix over `F`. -/
def walshHadamard (F : Type*) [Ring F] (n : ℕ) : Matrix (Bits n) (Bits n) F :=
  .of fun x y => if innerProduct x y then -1 else 1

/-- The fraction of the pairs `(x, y)` that have the property `P`. -/
def fraction {n : ℕ} (P : Bits n → Bits n → Prop) : ℝ := (unif (Bits n × Bits n)).pr fun p => P p.1 p.2

/-! ## Depth-two threshold circuits -/

/-- A linear threshold gate with inputs `ι` and arbitrary real weights. -/
structure ThresholdGate (ι : Type) where
  weight : ι → ℝ
  threshold : ℝ

/-- A gate fires when the weights of the inputs that are 1 add up to at least the threshold. -/
def ThresholdGate.eval {ι : Type} [Fintype ι] (g : ThresholdGate ι) (z : ι → Bool) : Bool :=
  g.threshold ≤ ∑ i, if z i then g.weight i else 0

/-- A THR ∘ THR circuit. The bottom gates read the input. The output gate reads the input and the bottom gates. -/
structure DepthTwoCircuit (ι : Type) where
  width : ℕ
  bottom : Fin width → ThresholdGate ι
  output : ThresholdGate (ι ⊕ Fin width)

/-- The number of gates. -/
def DepthTwoCircuit.size {ι : Type} (C : DepthTwoCircuit ι) : ℕ := C.width + 1

/-- The output of the circuit. -/
def DepthTwoCircuit.eval {ι : Type} [Fintype ι] (C : DepthTwoCircuit ι) (z : ι → Bool) : Bool :=
  C.output.eval (Sum.elim z fun j => (C.bottom j).eval z)

/-! ## Communication classes -/

/-- A communication problem: for each `n`, a Boolean function of Alice's `n` bits and Bob's `n` bits. -/
abbrev Problem : Type := ∀ n, Bits n → Bits n → Bool

/-- Alice computes `s` bits from `x` and Bob computes `s` bits from `y`, in any way they like. From these bits, a
circuit of depth `h` with at most `s` AND and OR gates computes `f x y`. The fan-in is unbounded, and negations are
free. -/
def HasCircuitAfterPreprocessing {n : ℕ} (f : Bits n → Bits n → Bool) (s h : ℕ) : Prop :=
  ∃ (alice bob : Bits n → Bits s) (g : (Fin s ⊕ Fin s → Bool) → Bool),
    Complexity.InSizeDepth .andOr g s h ∧ ∀ x y, f x y = g (Sum.elim (alice x) (bob y))

/-- `HasQuantifiers ℓ k P` says that `P x y` has the form `∃ u₁, ∀ u₂, ∃ u₃, …`, with `k` quantifiers over strings of
`ℓ` bits. After them comes the OR (for even `k`) or the AND (for odd `k`) of a condition that Alice can check and a
condition that Bob can check. -/
def HasQuantifiers {n : ℕ} (ℓ : ℕ) : ℕ → (Bits n → Bits n → Prop) → Prop
  | 0, P => ∃ alice bob : Bits n → Prop, ∀ x y, P x y ↔ alice x ∨ bob y
  | k + 1, P => ∃ Q : Bits ℓ → Bits n → Bits n → Prop, (∀ u, HasQuantifiers ℓ k (Q u)) ∧ ∀ x y, P x y ↔ ∃ u, ¬Q u x y

/-- The polynomial hierarchy of Babai, Frankl and Simon: a constant number of quantifiers over `polylog(n)` bits. -/
def PHcc : Set Problem :=
  {f | ∃ (ℓ : ℕ → ℕ) (k : ℕ), Shared.PolylogBounded ℓ ∧ ∀ n, HasQuantifiers (ℓ n) k fun x y => f n x y}

/-- Their polynomial space: `polylog(n)` quantifiers over `polylog(n)` bits. -/
def PSPACEcc : Set Problem :=
  {f | ∃ ℓ k : ℕ → ℕ, Shared.PolylogBounded ℓ ∧ Shared.PolylogBounded k ∧
    ∀ n, HasQuantifiers (ℓ n) (k n) fun x y => f n x y}

/-- The class ⊕P of communication complexity. There are at most `2 ^ polylog(n)` rectangles `A i × B i`, and the problem
is to tell whether `(x, y)` lies in an odd number of them. -/
def ParityPcc : Set Problem :=
  {f | ∃ s : ℕ → ℕ, Shared.QuasiPolyBounded s ∧
    ∀ n, ∃ A B : Fin (s n) → Finset (Bits n), ∀ x y, f n x y ↔ Odd #{i | x ∈ A i ∧ y ∈ B i}}

/-! ## Tensor networks in the plane -/

/-- The Euclidean plane. -/
abbrev Plane : Type := ℂ

/-- A tensor network in the plane, with real entries. For each `i : ι`, one bit enters at the point `input i` and one
bit leaves at the point `output i`. Every wire carries one bit, so a wire of `b` bits is `b` parallel wires. Wires may
cross. A node has an arbitrary table of entries, indexed by the bits on its wires, its inputs and its outputs. -/
structure Network {ι : Type} (input output : ι → Plane) where
  nodes : ℕ
  wires : ℕ
  place : Fin nodes → Plane
  ends : Fin wires → Fin nodes × Fin nodes
  inputNode : ι → Fin nodes
  outputNode : ι → Fin nodes
  place_inputNode : ∀ i, place (inputNode i) = input i
  place_outputNode : ∀ i, place (outputNode i) = output i
  entry : ∀ v, ({w // (ends w).1 = v ∨ (ends w).2 = v} → Bool) →
    ({i // inputNode i = v} → Bool) → ({i // outputNode i = v} → Bool) → ℝ

variable {ι : Type} {input output : ι → Plane}

/-- The operator that a network computes. For the output `y` and the input `x`, multiply the entries of all nodes, and
sum over the bits on the wires. -/
def Network.value (G : Network input output) : Matrix (ι → Bool) (ι → Bool) ℝ :=
  .of fun y x => ∑ z : Bits G.wires, ∏ v, G.entry v (fun w => z w) (fun i => x i) fun i => y i

/-- All entries of all nodes are integers. -/
def Network.IsIntegral (G : Network input output) : Prop := ∀ v z x y, ∃ k : ℤ, G.entry v z x y = k

/-- The total length of the wires. Nodes cost nothing. -/
def Network.length (G : Network input output) : ℝ := ∑ w, dist (G.place (G.ends w).1) (G.place (G.ends w).2)

/-- A wire of `n₁` bits from `a` to `c`, and a wire of `n₂` bits from `b` to `d`. They are not parallel, and they meet
in an interior point. As an operator from `a, b` to `c, d`, the two wires are the identity matrix. -/
structure Crossing where
  (a b c d : Plane)
  (n₁ n₂ : ℕ)
  not_parallel : LinearIndependent ℝ ![c - a, d - b]
  meet : (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty

namespace Crossing

variable (X : Crossing)

/-- The length of the two straight wires. -/
def length : ℝ := X.n₁ * dist X.a X.c + X.n₂ * dist X.b X.d

/-- The matrices whose columns are indexed by the bits at `a, b` and whose rows are indexed by the bits at `c, d`. -/
abbrev Operator (R : Type) : Type := Matrix (Fin X.n₁ ⊕ Fin X.n₂ → Bool) (Fin X.n₁ ⊕ Fin X.n₂ → Bool) R

/-- The networks that have the same inputs and outputs as the crossing. -/
protected abbrev Network : Type :=
  ThresholdCircuits.Network (ι := Fin X.n₁ ⊕ Fin X.n₂)
    (Sum.elim (fun _ => X.a) fun _ => X.b) (Sum.elim (fun _ => X.c) fun _ => X.d)

/-- The four end points can be connected to each other by segments of total length `L`. -/
def EndsConnectedBy (L : ℝ) : Prop :=
  ∃ segments : List (Plane × Plane), (segments.map fun s => dist s.1 s.2).sum = L ∧
    ∀ p ∈ [X.b, X.c, X.d], Relation.EqvGen (fun u v => (u, v) ∈ segments) X.a p

end Crossing

end ThresholdCircuits
