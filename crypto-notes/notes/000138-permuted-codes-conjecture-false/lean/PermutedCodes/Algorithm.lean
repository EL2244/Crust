import PermutedCodes.Definitions
import Shared.Algebra.MvPolynomial.Dimension
import Shared.Algebra.MvPolynomial.Multiplicity

/-!
# The algorithm of Theorem 1.3

The test as Section 7.3 prints it, with the unknowns and the equations of its linear system. No refutation depends on what
is written here: it matters only for knowing which test refutes the conjecture, and how large its system is.

A monomial in `T` variables is given by its exponents, and `taylor a Ψ` is the polynomial `Ψ(a + X)`.
-/

noncomputable section

namespace PermutedCodes.Algorithm

open Finset MvPolynomial
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {N T : ℕ}

/-- The number `T` of samples that are read. -/
def rows (N : ℕ) : ℕ := ⌈7 * Real.logb 2 N⌉₊

/-- The list `L(y)` of candidates for a column: the points that some relabeling takes to `y`, in all but 1% of the
entries. -/
def list (y : Fin T → K) : Finset (Fin T → K) := {a | ∃ π : Equiv.Perm K, hammingDist y (π ∘ a) ≤ T / 100}

/-- The unknowns are the coefficients of a polynomial `Ψ` of degree at most `2 T`. -/
def unknowns (T : ℕ) : Finset (Fin T →₀ ℕ) := monomialsUpToDegree (Fin T) (2 * T)

/-- There is an equation for each Taylor coefficient of degree below `T`, at each candidate for each column but the last. -/
def equations (y : Fin N → Fin T → K) : Finset ((Fin T →₀ ℕ) × (Fin T → K)) :=
  {s ∈ unknowns T | s.degree < T} ×ˢ Finset.biUnion {i : Fin N | i.1 + 1 < N} fun i => list (y i)

/-- The space `V` of solutions: the polynomials for which all those Taylor coefficients are zero. -/
def V (y : Fin N → Fin T → K) : Set (MvPolynomial (Fin T) K) :=
  {Ψ | Ψ.support ⊆ unknowns T ∧ ∀ s a, (s, a) ∈ equations y → (taylor a Ψ).coeff s = 0}

variable (K) in
/-- Accept if all of `V` vanishes, to order above `T / 32`, at some candidate for the last column. If there are fewer than
`T` samples, the missing ones are read as zero. The paper rejects in that case, which no bound on the advantage concerns. -/
def test : Test K := fun ⟨Q, N, Y⟩ =>
  let T := rows N
  let y (i : Fin N) (t : Fin T) : K := if h : t.1 < Q then Y ⟨t, h⟩ i else 0
  ∃ last : Fin N, last.1 + 1 = N ∧ ∃ a ∈ list (y last), ∀ Ψ ∈ V y, Ψ.VanishesToOrder a (T / 32 + 1)

end PermutedCodes.Algorithm
