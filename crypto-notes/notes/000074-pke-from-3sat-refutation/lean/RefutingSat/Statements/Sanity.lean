import RefutingSat.Statements.PartTwo

/-!
# The hypotheses mean what they should

These statements test the definitions, and the main theorems do not depend on them. `HardToRefute` and `HintIsHard` are
tested from both sides.
-/

noncomputable section
namespace RefutingSat
open Cryptography Filter

/-- A random formula with many clauses per variable is almost certainly unsatisfiable. -/
def RarelySatisfiable : Prop :=
  ∀ (model : Model) (k n m : ℕ) [NeZero n], (randomFormula model k n m).pr Satisfiable ≤ 2 ^ n * (1 - 1 / 2 ^ k) ^ m

/-- So circuits of exponential size do refute, by trying all assignments. -/
def ExhaustiveSearchRefutes : Prop :=
  ∃ c : ℕ, ∀ (model : Model) (n m : ℕ) [NeZero n], 6 * (n + 1) ≤ m → ¬HardToRefute model 3 n m ((2 ^ n + m + 2) ^ c)

/-- Circuits with fewer than about `√n` gates do not refute. So the hypothesis is true at some sizes. -/
def TinyCircuitsDoNotRefute : Prop :=
  ∀ (model : Model) (n m S : ℕ) [NeZero n], 18 * (S + 1) ^ 2 ≤ n → HardToRefute model 3 n m S

/-- If refutation is hard, then it is hard with fewer clauses and for smaller circuits, since a circuit may ignore
clauses. So hypotheses get stronger upward and to the right in Figure 1. -/
def HardnessIsMonotone : Prop :=
  ∀ (model : Model) (k n m S : ℕ) [NeZero n], HardToRefute model k n m S → ∀ m' ≤ m, ∀ S' ≤ S, HardToRefute model k n m' S'

/-- The usual reason to believe the hypothesis (Section 6): it holds if some way of planting a solution looks random. -/
def PlantingImpliesHardness : Prop :=
  ∀ (model : Model) (k n m S : ℕ) [NeZero n] (planted : Law (Formula k n m)), ∀ ε < (1 / 2 : ℝ),
    (∀ Φ ∈ planted.support, Satisfiable Φ) → planted ≈[S, ε] randomFormula model k n m → HardToRefute model k n m S

/-- The hypothesis on `k`-partite formulas is no stronger than that on uniform formulas, since all `k` parts of an
assignment may be the same. -/
def PartiteHardnessIsWeaker : Prop :=
  ∀ k clauses size, RefutationIsHard .uniform k clauses size → PartiteRefutationIsHard k clauses size

/-- `HardnessIsMonotone` holds for the asymptotic hypotheses too, in all three models. So a hypothesis with rounded
numbers of clauses and of gates implies one with slightly smaller exponents. -/
def RoundingIsHarmless : Prop :=
  ∀ (k : ℕ) (clauses clauses' size size' : ℝ → ℝ),
    (∀ᶠ v : ℕ in atTop, clauses' (2 ^ v) ≤ clauses (2 ^ v) ∧ size' (2 ^ v) ≤ size (2 ^ v)) →
      (PartiteRefutationIsHard k clauses size → PartiteRefutationIsHard k clauses' size') ∧
      ∀ model, RefutationIsHard model k clauses size → RefutationIsHard model k clauses' size'

/-- Exhaustive search decides SAT, and refutes in all three models. So these hypotheses fail at exponents above 1. -/
def ExhaustiveSearchDecides : Prop :=
  ∀ k, ∀ σ > (1 : ℝ), ¬SatIsHard k σ ∧ ∀ ε > (0 : ℝ), ¬HardInSomeModel k (· ^ (1 + ε)) fun n => 2 ^ n ^ σ

/-- The hint problem is not hard for lack of information. The hints nearly always determine the secret, so a search through
all secrets solves it in size `2 ^ O(M)`, where `M = 2 ^ u`. -/
def LargeCircuitsSolveHints : Prop := ∃ c, ∀ᶠ u in atTop, ¬HintIsHard u (c * 2 ^ u)

/-- Circuits with fewer than about `M ^ 3 / 2` gates do not solve it, because they cannot read the whole public circuit. -/
def TinyCircuitsDoNotSolveHints : Prop := ∀ u L, L + 1 ≤ 3 * u → HintIsHard u L

/-- Security at an exponent above 1 is more than polynomial security. -/
def ExponentAboveOneIsSuperpolynomial : Prop :=
  ∀ β > (1 : ℝ), CCAEncryptionExists (AtExponent β) → CCAEncryptionExists Polynomially

end RefutingSat
