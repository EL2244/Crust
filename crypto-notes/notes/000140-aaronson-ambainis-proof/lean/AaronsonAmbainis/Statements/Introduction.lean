import Shared.Algebra.MvPolynomial.Defs
import Shared.Complexity.Definitions.DecisionTree
import Shared.Cryptography.Definitions.Queries
import Shared.Probability.Definitions
import Shared.Quantum.Definitions.Queries

/-!
# The two main theorems

Theorems 1.1 and 1.2 of the paper. Apart from the two influences defined here, they use only Mathlib and standard notions
of the shared library: the degree of a function, decision trees, quantum query algorithms and the uniform distribution.
-/

noncomputable section
namespace AaronsonAmbainis
open Function Shared.Quantum

/-! ## The simulation conjecture -/

/-- **Theorem 1.1.** The acceptance probability of a quantum algorithm with `T` queries to `n` bits can be approximated
within `ε`, on all but a fraction `δ` of the inputs, by a decision tree of depth `O(T⁵ log³(1/δ) / ε³)`. -/
def SimulationTheorem : Prop :=
  ∃ C : ℝ, ∀ (n T : ℕ) (A : QueryAlgorithm (Fin n × Bool) Bool) (ε δ : ℝ),
    1 ≤ T → A.queries ≤ T → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 →
    ∃ g : Complexity.DecisionTree (Fin n) ℝ,
      g.depth ≤ C * T ^ 5 * Real.log (1 / δ) ^ 3 / ε ^ 3 ∧
      (unif (Fin n → Bool)).pr (fun x => ε < |A.acceptance (phaseOracle x) - g.eval x|) ≤ δ

/-- The same for a random oracle `H : X → Y`, queried by `|x, y⟩ ↦ |x, y + H x⟩`. The bound is that of Corollary 7.2, and
does not depend on the size of `X` or `Y`. -/
def RandomOracleSimulation : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (T : ℕ) (A : QueryAlgorithm (X × Y) Bool) (ε δ : ℝ),
    1 ≤ T → A.queries ≤ T → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    ∃ g : Cryptography.QueryAlg X Y ℝ,
      g.AtMost ⌊2 ^ 26 * T ^ 5 * ⌈Real.logb 2 (3 / δ)⌉₊ ^ 3 / ε ^ 3⌋₊ ∧ (∀ H, g.run H ∈ Set.Icc 0 1) ∧
      (unif (X → Y)).pr (fun H => ε < |A.acceptance (standardOracle H) - g.run H|) ≤ δ

/-! ## The Aaronson–Ambainis conjecture -/

/-- The influence of bit `i`: the mean square of the change in `f` when the bit is flipped. -/
def bitInfluence {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ :=
  (unif (Fin n → Bool)).ex fun x => (f x - f (update x i (!x i))) ^ 2

/-- The `L₁` influence of bit `i`: the mean size of that change. -/
def bitInfluenceL1 {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ :=
  (unif (Fin n → Bool)).ex fun x => |f x - f (update x i (!x i))|

/-- **Theorem 1.2.** A polynomial of degree `d` with values in `[0, 1]` and variance `V > 0` has a bit of influence at
least `V³ / (2²¹ d⁸)` and of `L₁` influence at least `V^(3/2) / (1350 d⁴)`. -/
def InfluentialVariable : Prop :=
  ∀ (n d : ℕ) (f : (Fin n → Bool) → ℝ) (V : ℝ),
    1 ≤ d → HasCubeDegreeLE f d → (∀ x, f x ∈ Set.Icc 0 1) → (unif (Fin n → Bool)).variance f = V → 0 < V →
    ∃ i, V ^ 3 / (2 ^ 21 * d ^ 8) ≤ bitInfluence f i ∧ V ^ (3 / 2 : ℝ) / (1350 * d ^ 4) ≤ bitInfluenceL1 f i

end AaronsonAmbainis
