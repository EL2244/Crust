import Mathlib
import Shared.Algebra.MvPolynomial.Defs
import Shared.ProofSystems.CNF
import Shared.ProofSystems.Derivation
/-!
# Nullstellensatz, polynomial calculus and sums of squares

A polynomial `p` stands for the equation `p = 0`, with 0 for false and 1 for true. The systems are defined for any set of
axioms. A CNF gives one set in its own variables, `CNF.equations`, and one with a twin variable for each negation,
`CNF.twinEquations`. Polynomial calculus resolution (PCR) is polynomial calculus from the second.
-/
noncomputable section
namespace ProofSystems
open MvPolynomial
variable {V : Type} (K : Type) [Field K]

section
variable [DecidableEq V]

/-- The polynomial that is 1 where the clause is false and 0 where it is true. -/
def Clause.polynomial (A : Clause V) : MvPolynomial V K := ∏ l ∈ A.toFinset, if l.2 then 1 - X l.1 else X l.1

/-- The clauses, and the Boolean axioms `v² - v`. -/
inductive CNF.equations (Φ : CNF V) : MvPolynomial V K → Prop
  | clause {A : Clause V} : A ∈ Φ → equations Φ (A.polynomial K)
  | boolean (v : V) : equations Φ (X v ^ 2 - X v)

/-- With one variable for each literal, the polynomial of a clause is a monomial. -/
def Clause.twinMonomial (A : Clause V) : MvPolynomial (Literal V) K := ∏ l ∈ A.toFinset, X (l.1, !l.2)

/-- The clauses, and the Boolean axioms `v² - v` and `v + ¬v - 1`. -/
inductive CNF.twinEquations (Φ : CNF V) : MvPolynomial (Literal V) K → Prop
  | clause {A : Clause V} : A ∈ Φ → twinEquations Φ (A.twinMonomial K)
  | boolean (v : V) : twinEquations Φ (X (v, true) ^ 2 - X (v, true))
  | twin (v : V) : twinEquations Φ (X (v, true) + X (v, false) - 1)

end

variable {K}

/-- The total number of monomials in a list of polynomials. -/
def monomialCount (ps : List (MvPolynomial V K)) : ℕ := (ps.map fun p => p.support.card).sum

/-- There is an identity `∑ qᵢ aᵢ = 1` in which the `aᵢ` are axioms and every product has degree at most `d`. -/
def Nullstellensatz.RefutableInDegree (Axiom : MvPolynomial V K → Prop) (d : ℕ) : Prop :=
  ∃ terms : List (MvPolynomial V K × MvPolynomial V K),
    (∀ t ∈ terms, Axiom t.2 ∧ (t.1 * t.2).totalDegree ≤ d) ∧ (terms.map fun t => t.1 * t.2).sum = 1

namespace PolynomialCalculus

/-- A line is an axiom, a linear combination of two lines, or the product of a line and a variable. -/
inductive Infers (Axiom : MvPolynomial V K → Prop) : List (MvPolynomial V K) → MvPolynomial V K → Prop
  | given {p} : Axiom p → Infers Axiom [] p
  | combine (a b : K) (p q : MvPolynomial V K) : Infers Axiom [p, q] (C a * p + C b * q)
  | multiply (v : V) (p : MvPolynomial V K) : Infers Axiom [p] (X v * p)

/-- A derivation of `1 = 0`. Its size is `monomialCount lines`. -/
def Refutation (Axiom : MvPolynomial V K → Prop) (lines : List (MvPolynomial V K)) : Prop :=
  Derivation (Infers Axiom) lines ∧ 1 ∈ lines

/-- There is a refutation in which every line has degree at most `d`. -/
def RefutableInDegree (Axiom : MvPolynomial V K → Prop) (d : ℕ) : Prop :=
  ∃ lines, Refutation Axiom lines ∧ ∀ p ∈ lines, p.totalDegree ≤ d

end PolynomialCalculus

variable [DecidableEq V]

/-- A sum-of-squares refutation of `Φ`, with twin variables: an identity `-1 = ∑ Qᵢ² + ∑ P_A m_A`, where `m_A` is the monomial
of a clause, modulo the Boolean axioms. Two polynomials are equal modulo these axioms exactly when they agree at every
assignment, and that is how the identity is stated. -/
structure SumOfSquares (Φ : CNF V) where
  squared : List (MvPolynomial (Literal V) ℝ)
  multiplier : Fin Φ.length → MvPolynomial (Literal V) ℝ
  identity : ∀ x : V → Bool, eval (fun l : Literal V => if x l.1 = l.2 then (1 : ℝ) else 0)
    ((squared.map (· ^ 2)).sum + ∑ j, multiplier j * Clause.twinMonomial ℝ (Φ.get j)) = -1

/-- The total number of monomials in the `Qᵢ` and the `P_A`. The multipliers of the Boolean axioms and the bits of the
coefficients are not counted. -/
def SumOfSquares.size {Φ : CNF V} (R : SumOfSquares Φ) : ℕ := monomialCount (R.squared ++ List.ofFn R.multiplier)

end ProofSystems
