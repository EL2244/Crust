import NumberPartitioning.Definitions.Coefficients
import Shared.Quantum.Definitions.Efficient

/-!
# Number partitioning and number balancing (Definition 4.1)

The two assumptions speak of quantum circuits with classical advice, made of NOT, CNOT, Toffoli and Hadamard gates. The size
of a circuit is its number of gates and ancillas. More kinds of gates would only make the assumptions stronger.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Shared.Quantum MeasureTheory Filter

/-! ## The two problems -/

/-- The first `t` binary digits of a number in `[0, 1]`, starting with the one before the point. (`Real.digits` starts after
the point, hence the halving.) -/
def leadingDigits (t : ℕ) (a : ℝ) : Str t := fun i => (Real.digits (a / 2) 2 i).val

variable {N : ℕ}

/-- Every number has a sign, and the discrepancy is at most `δ`. -/
def IsPartition (δ : ℝ) (a : Fin N → ℝ) (x : Fin N → Coeff 1) : Prop := (∀ i, (x i).val ≠ 0) ∧ |combination x a| ≤ δ

/-- The same, except that some of the numbers may be left out. -/
def IsBalancing (δ : ℝ) (a : Fin N → ℝ) (x : Fin N → Coeff 1) : Prop := (∃ i, (x i).val ≠ 0) ∧ |combination x a| ≤ δ

/-- The distribution of `N` independent uniform numbers in `[0, 1]`. -/
def uniformList (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi fun _ => volume.restrict (Set.Icc 0 1)

/-- A quantum circuit of the given size reads the leading digits of `N` uniform numbers, and finds a partition with the given
discrepancy, with at least the given probability. -/
def CanPartition (N precision size : ℕ) (discrepancy probability : ℝ) : Prop :=
  ∃ A : (Fin N → Str precision) → Law (Fin N → Coeff 1), HasQCirc toffoliHadamard .classical A size ∧
    probability ≤ ∫ a, (A fun i => leadingDigits precision (a i)).pr (IsPartition discrepancy a) ∂uniformList N

/-- The same for balancing, on every list of `N` numbers in `[0, 1]`. -/
def CanBalance (N precision size : ℕ) (discrepancy probability : ℝ) : Prop :=
  ∃ A : (Fin N → Str precision) → Law (Fin N → Coeff 1), HasQCirc toffoliHadamard .classical A size ∧
    ∀ a : Fin N → ℝ, (∀ i, a i ∈ Set.Icc 0 1) →
      probability ≤ (A fun i => leadingDigits precision (a i)).pr (IsBalancing discrepancy a)

/-! ## The two assumptions -/

/-- **Part(g).** For all large `N`, no circuit of size `N polylog N` cancels `g N` bits in a random list with probability
`1/2`. -/
def PartitioningIsHard (g : ℕ → ℝ) : Prop :=
  ∀ c : ℕ, ∀ᶠ N : ℕ in atTop, ¬CanPartition N (Nat.log 2 N ^ c) (N * Nat.log 2 N ^ c) (2 ^ (-g N)) (1 / 2)

/-- **Bal(C).** For all large `N`, no circuit of size `N polylog N` balances every list to within `N ^ (-C log N)` with
probability `1/2`. -/
def BalancingIsHard (C : ℝ) : Prop :=
  ∀ c : ℕ, ∀ᶠ N : ℕ in atTop, ¬CanBalance N (Nat.log 2 N ^ c) (N * Nat.log 2 N ^ c) (N ^ (-C * Real.logb 2 N)) (1 / 2)

end NumberPartitioning
