import Shared.Algebra.Codes.Defs
import Shared.Complexity.Bits.Basic
import Shared.Cryptography.Definitions.Attackers

/-!
# Code equivalence: the search problem and the decision problem

These are the definitions of Section 1 of the paper. Fields, matrices and the reduced row echelon form are Mathlib's. From the
shared library we use

* `LinearCode F (Fin n)`, a subspace of `Fⁿ`, and `ofGenerator G`, the span of the rows of `G`;
* `Law α`, a probability distribution (a `PMF` of finite support), with `unif`, `cond` (conditioning) and `pr`;
* `HasCirc f s`: a Boolean circuit with at most `s` gates of fan-in two computes `f`;
* `HasOracleCirc A s`: the same, where a gate may also call the oracle that is the first argument of `A`.

The instance `Bits F` says how a field element is written as bits, and a matrix is written entry by entry. The definitions
that speak of circuits are meaningful only if distinct elements are distinct strings, so every statement about them asks for
`Faithful F`. Circuits are deterministic, since coins could be fixed by averaging. A solver outputs a monomial map on every input,
since checking an output is cheap (`solvable_of_any_output`).
-/

noncomputable section
namespace SearchToDecision
open Complexity Cryptography LinearCode

/-! ## Monomial maps -/

/-- A monomial map `g = (π, γ)` permutes the columns `ι` and multiplies them by nonzero scalars. -/
@[ext] structure MonomialMap (F : Type) [Field F] (ι : Type) where
  /-- The permutation `π`. -/
  perm : Equiv.Perm ι
  /-- The scalars `γ`. -/
  scalar : ι → Fˣ

variable {F : Type} [Field F] {n k : ℕ}

namespace MonomialMap
variable {ι : Type}

instance : Nonempty (MonomialMap F ι) := ⟨⟨1, 1⟩⟩

instance [Finite F] [Finite ι] : Finite (MonomialMap F ι) :=
  .of_surjective (fun p : Equiv.Perm ι × (ι → Fˣ) => ⟨p.1, p.2⟩) fun g => ⟨(g.perm, g.scalar), rfl⟩

/-- The matrix of `g`. It sends the row vector `v` to the word with entries `γ j * v (π j)`. -/
def matrix [DecidableEq ι] (g : MonomialMap F ι) : Matrix ι ι F :=
  .of fun i j => if i = g.perm j then g.scalar j else 0

/-- The code `C g`. -/
def image [Fintype ι] [DecidableEq ι] (g : MonomialMap F ι) (C : LinearCode F ι) : LinearCode F ι :=
  C.map g.matrix.vecMulLinear

/-- A monomial map is written as its matrix. -/
instance [Bits F] [Finite ι] [DecidableEq ι] : Bits (MonomialMap F ι) := .comap matrix

end MonomialMap

/-! ## How codes are presented -/

/-- The generator matrix in reduced row echelon form of a code of dimension `k`. There is exactly one (`eq_echelon_iff`). -/
def echelon (k : ℕ) (C : LinearCode F (Fin n)) : Matrix (Fin k) (Fin n) F :=
  Classical.epsilon fun G => G.IsReducedRowEchelon ∧ ofGenerator G = C

/-- The input of a distinguisher or a solver: two generator matrices of length `n` and dimension `k`. -/
abbrev Input (F : Type) (n k : ℕ) : Type := Matrix (Fin k) (Fin n) F × Matrix (Fin k) (Fin n) F

/-- Both codes of a pair are given in reduced row echelon form. -/
def present (k : ℕ) (pair : LinearCode F (Fin n) × LinearCode F (Fin n)) : Input F n k :=
  (echelon k pair.1, echelon k pair.2)

/-! ## The two problems -/

variable [Fintype F]

section
variable (F n k)

/-- A uniformly random code of length `n` and dimension `k ≤ n`. -/
def randomCode : Law (LinearCode F (Fin n)) := (unif _).cond fun C => dim C = k

/-- The pair `(C, C g)`, for a uniform code `C` and a uniform monomial map `g`. -/
def equivalentCodes : Law (LinearCode F (Fin n) × LinearCode F (Fin n)) := do
  let C ← randomCode F n k
  let g ← unif (MonomialMap F (Fin n))
  return (C, g.image C)

/-- A pair `(C, C')` of independent uniform codes. -/
def independentCodes : Law (LinearCode F (Fin n) × LinearCode F (Fin n)) :=
  (randomCode F n k).prod (randomCode F n k)

end

/-- The advantage of `D` in telling equivalent codes from independent ones. -/
def advantage (D : Input F n k → Bool) : ℝ :=
  |((equivalentCodes F n k).pr fun pair => D (present k pair)) -
    (independentCodes F n k).pr fun pair => D (present k pair)|

/-- The probability that `A`, given `(C, C g)`, outputs some `g'` with `C g' = C g`. -/
def success (A : Input F n k → MonomialMap F (Fin n)) : ℝ :=
  (equivalentCodes F n k).pr fun pair => (A (present k pair)).image pair.1 = pair.2

variable (F) [Bits F]

/-- Some circuit of size at most `S` has advantage at least `ε` at length `n` and dimension `k`. -/
def Distinguishable (n k : ℕ) (S ε : ℝ) : Prop := ∃ D : Input F n k → Bool, HasCirc D ⌊S⌋₊ ∧ ε ≤ advantage D

/-- Some circuit of size at most `S` solves the search problem `SCE(n, k)` with success probability at least `p`. -/
def Solvable (n k : ℕ) (S p : ℝ) : Prop :=
  ∃ A : Input F n k → MonomialMap F (Fin n), HasCirc A ⌊S⌋₊ ∧ p ≤ success A

/-- A non-uniform reduction that uses the distinguisher only as a subroutine. For every function `D`, efficient or not, with
advantage at least `ε` at `(n, k)`, some circuit with at most `T` gates, of which some call `D`, solves `SCE(n', k')` with
success probability at least `p`. The circuit may depend on `D`. -/
def BlackBoxReduction (n k : ℕ) (ε : ℝ) (n' k' : ℕ) (T p : ℝ) : Prop :=
  ∀ D : Input F n k → Bool, ε ≤ advantage D →
    ∃ A : (Input F n k → Bool) → Input F n' k' → MonomialMap F (Fin n'), HasOracleCirc A ⌊T⌋₊ ∧ p ≤ success (A D)

/-! ## The assumptions, at rate `R` -/

open Filter

/-- No circuit of polynomial size solves the search problem with the constant success probability `p`. -/
def SearchIsHard (R p : ℝ) : Prop := ∀ d : ℕ, ∀ᶠ n : ℕ in atTop, ¬Solvable F n ⌊R * n⌋₊ (n ^ d) p

/-- No circuit of polynomial size solves the search problem with noticeable probability. -/
def SearchIsStronglyHard (R : ℝ) : Prop := ∀ d : ℕ, ∀ᶠ n : ℕ in atTop, ¬Solvable F n ⌊R * n⌋₊ (n ^ d) (1 / n ^ d)

/-- No circuit of polynomial size recognizes equivalent codes with noticeable advantage. -/
def DecisionIsHard (R : ℝ) : Prop := ∀ d : ℕ, ∀ᶠ n : ℕ in atTop, ¬Distinguishable F n ⌊R * n⌋₊ (n ^ d) (1 / n ^ d)

end SearchToDecision
