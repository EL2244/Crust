import Mathlib
import Shared.Algebra.MvPolynomial.Defs
import Shared.ProofSystems.CNF
import Shared.ProofSystems.Derivation
/-!
# The Lovász–Schrijver systems

LS and LS₊, as Grigoriev, Hirsch and Pasechnik define them. A real polynomial `f` stands for the inequality `f ≥ 0`. The
length of a refutation is `lines.length`. Coefficients are real numbers and are not counted.
-/
noncomputable section
namespace ProofSystems.LovaszSchrijver
open MvPolynomial
variable {V : Type} [DecidableEq V]

/-- The polynomial `v` or `1 - v`. -/
def literal (l : Literal V) : MvPolynomial V ℝ := if l.2 then X l.1 else 1 - X l.1

/-- The axioms and rules of LS. -/
inductive Infers (Φ : CNF V) : List (MvPolynomial V ℝ) → MvPolynomial V ℝ → Prop
  /-- The literals of a clause add up to at least 1. -/
  | clause {A : Clause V} : A ∈ Φ → Infers Φ [] (∑ l ∈ A.toFinset, literal l - 1)
  /-- `0 ≤ v ≤ 1`. -/
  | bound (l : Literal V) : Infers Φ [] (literal l)
  | sq_ge (v : V) : Infers Φ [] (X v ^ 2 - X v)
  | sq_le (v : V) : Infers Φ [] (X v - X v ^ 2)
  /-- A nonnegative combination of any number of lines. -/
  | combine (terms : List (ℝ × MvPolynomial V ℝ)) : (∀ t ∈ terms, 0 ≤ t.1) →
      Infers Φ (terms.map (·.2)) (terms.map fun t => C t.1 * t.2).sum
  /-- A linear line times `v` or `1 - v`. -/
  | multiply {f : MvPolynomial V ℝ} (l : Literal V) : f.totalDegree ≤ 1 → Infers Φ [f] (literal l * f)

/-- LS₊ also has the square of every affine function as an axiom. -/
inductive InfersPlus (Φ : CNF V) : List (MvPolynomial V ℝ) → MvPolynomial V ℝ → Prop
  | ls {premises f} : Infers Φ premises f → InfersPlus Φ premises f
  | square {f : MvPolynomial V ℝ} : f.totalDegree ≤ 1 → InfersPlus Φ [] (f ^ 2)

/-- A derivation of `-1 ≥ 0` in LS. -/
def Refutation (Φ : CNF V) (lines : List (MvPolynomial V ℝ)) : Prop := Derivation (Infers Φ) lines ∧ -1 ∈ lines

/-- A derivation of `-1 ≥ 0` in LS₊. -/
def RefutationPlus (Φ : CNF V) (lines : List (MvPolynomial V ℝ)) : Prop := Derivation (InfersPlus Φ) lines ∧ -1 ∈ lines

end ProofSystems.LovaszSchrijver
