import Majority.Definitions.Formulas
import Majority.Definitions.Circuits

/-!
# The definitions mean what they should

These statements are not results of the paper. They show that the least sizes are attained, that each model computes
everything that it should, and that the other definitions give the expected values in familiar cases.
-/

namespace Majority
open Complexity

/-- Every function has formulas of the sizes that we assign to it. -/
def SizesAreAttained : Prop :=
  ∀ (n : ℕ) (f : BoolFn (Fin n)),
    (∃ F : DeMorganFormula (Fin n), F.eval = f ∧ F.size = L f) ∧
    (∃ F, evalParities F = f ∧ F.size = Lxor f) ∧
    (Monotone f ↔ ∃ F : DeMorganFormula (Fin n), F.IsMonotone ∧ F.eval = f ∧ F.size = Lmon f)

/-- The parity of n variables has size between n² and 4 n², and takes one parity leaf. -/
def SizeOfParity : Prop :=
  ∀ n ≥ 1,
    let f : BoolFn (Fin n) := parity Finset.univ
    n ^ 2 ≤ L f ∧ L f ≤ 4 * n ^ 2 ∧ Lxor f = 1

/-- A random restriction leaves each variable free with probability p, and gives it each value with probability
(1 - p) / 2. -/
def RestrictionProbabilities : Prop :=
  ∀ (n : ℕ) (p : ℝ) (ρ : Restriction (Fin n)), 0 ≤ p → p ≤ 1 →
    (randomRestriction (Fin n) p).mass ρ = ∏ i, if ρ i = none then p else (1 - p) / 2

/-- Every monotone function has a monotone circuit, and every function has a circuit of AND, OR and NOT gates. -/
def CircuitsExist : Prop :=
  ∀ (n : ℕ) (f : BoolFn (Fin n)), (Monotone f → ∃ size, InSize .monotone f size) ∧ ∃ size, InSize andOrNot f size

/-- Inverters can meet the hypotheses of Theorem 17.3: n NOT gates side by side have linear size and depth 1. -/
def InvertersExist : Prop :=
  ∀ n : ℕ, ∃ C : Circuit (Fin n) (Fin n),
    C.Over andOrNot ∧ (∀ i, Computes C fun x => !x i) ∧ C.size = n ∧ C.DepthAtMost 1 ∧ negations C = n

/-- Along a chain, a monotone function changes at most once, and parity can change at every step. -/
def AlternationExamples : Prop :=
  ∀ n : ℕ, (∀ f : BoolFn (Fin n), Monotone f → alternation f ≤ 1) ∧ alternation (parity (.univ : Finset (Fin n))) = n

/-- log* is monotone and counts the height of a tower of twos. -/
def LogStarOfTowers : Prop :=
  Monotone logStar ∧ logStar 1 = 0 ∧ ∀ n ≥ 1, logStar (2 ^ n) = logStar n + 1

end Majority
