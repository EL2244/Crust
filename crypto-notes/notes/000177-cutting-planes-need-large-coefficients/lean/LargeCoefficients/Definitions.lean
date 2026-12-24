import Mathlib
import Shared.ProofSystems.CuttingPlanes
import Shared.Complexity.Definitions.PolyTime
import Shared.Complexity.Definitions.Circuit
/-!
# The notions in the two main theorems

CNFs, cutting planes, Boolean circuits and polynomial time on Turing machines come from the shared library. This file adds
a bound on coefficients, monotone real circuits, and the word "explicit".
-/
namespace LargeCoefficients
open ProofSystems CuttingPlanes Complexity

/-- Every coefficient of every line has absolute value less than `B`. The right sides of the lines are not restricted. -/
def CoefficientsBelow {V : Type} (lines : List (Inequality V)) (B : ℝ) : Prop :=
  ∀ line ∈ lines, ∀ v, |(line.coeff v : ℝ)| < B

/-- The right sides have absolute value less than `B` as well, so that the lines are short when written in binary. -/
def NumbersBelow {V : Type} (lines : List (Inequality V)) (B : ℝ) : Prop :=
  CoefficientsBelow lines B ∧ ∀ line ∈ lines, |(line.bound : ℝ)| < B

/-! ## Monotone real circuits

A circuit is the list of the functions on its wires, each computed from earlier ones. Its size is the length of the list,
so the inputs that it reads are counted. -/

/-- The real number on a wire, as a function of the input bits. -/
abbrev Wire (ι : Type) := (ι → Bool) → ℝ

variable {ι : Type}

/-- `RealGate B args g`: the wire `g` is an input, or an operation from `B` applied to the two wires `args`. -/
inductive RealGate (B : Set (ℝ → ℝ → ℝ)) : List (Wire ι) → Wire ι → Prop
  | input (i : ι) : RealGate B [] fun x => if x i then 1 else 0
  | apply {φ} (f g : Wire ι) : φ ∈ B → RealGate B [f, g] fun x => φ (f x) (g x)

/-- The nondecreasing functions of two arguments. The constants are among them. -/
def nondecreasing : Set (ℝ → ℝ → ℝ) := {φ | Monotone (Function.uncurry φ)}

/-- `wires` is a monotone real circuit for `f`, in the sense of Pudlák. -/
def MonotoneRealCircuit (f : (ι → Bool) → Bool) (wires : List (Wire ι)) : Prop :=
  Derivation (RealGate nondecreasing) wires ∧ (fun x => if f x then 1 else 0) ∈ wires

/-- `wires` is a circuit of sums, minima and maxima, and `f` compares one of its wires with a constant. -/
def MinMaxPlusCircuit (f : (ι → Bool) → Bool) (wires : List (Wire ι)) : Prop :=
  Derivation (RealGate {(· + ·), min, max}) wires ∧ ∃ g ∈ wires, ∃ T : ℝ, ∀ x, f x = true ↔ T ≤ g x

/-! ## Explicit families

The index `i` is written in unary, and the `i`-th member has size at least `i`. So the family is infinite, and the time is
polynomial in the size of the member. -/

/-- A Turing machine writes down the `i`-th CNF in polynomial time. -/
def ExplicitCNFs {n : ℕ → ℕ} (Φ : ∀ i, CNF (Fin (n i))) : Prop :=
  (∀ i, i ≤ (Φ i).length) ∧ PolyTime n ∧ PolyTime Φ

/-- A Turing machine evaluates the `i`-th function in polynomial time. -/
def ExplicitFunctions {m : ℕ → ℕ} (f : ∀ i, (Fin (m i) → Bool) → Bool) : Prop :=
  (∀ i, i ≤ m i) ∧ PolyTime m ∧ PolyTime fun x : Σ i, Fin (m i) → Bool => f x.1 x.2

end LargeCoefficients
