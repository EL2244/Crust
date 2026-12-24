import Nechiporuk.Definitions.Programs

/-!
# Nechiporuk's method and ours

These definitions are needed only for the statements about the methods themselves: how they bound the size of a program, and
how high they can go. A *block* is a set `Y` of variables.
-/

noncomputable section

namespace Nechiporuk

variable {ι α K : Type} [Field K]

open Classical in
/-- The input (ρ, y), which agrees with `y` on the block `Y` and with `ρ` outside it. -/
def combine (Y : Set ι) (ρ y : ι → α) : ι → α := Y.piecewise y ρ

open Function in
/-- The blocks are not empty, and are pairwise disjoint. -/
def DisjointBlocks {l : ℕ} (Y : Fin l → Set ι) : Prop := (∀ i, (Y i).Nonempty) ∧ Pairwise (Disjoint on Y)

/-- The number of edges that read the block. -/
def Network.reads (G : Network ι) (Y : Set ι) : ℕ := {e | ∃ i ∈ Y, ∃ b, G.label e = some (i, b)}.ncard

/-- The number of occurrences of variables of the block. -/
def AlgebraicProgram.occurrencesIn (P : AlgebraicProgram K ι) (Y : Set ι) : ℕ :=
  ∑ e, {i ∈ Y | P.coefficient e i ≠ 0}.ncard

/-! ## Nechiporuk's count -/

/-- The number of distinct subfunctions of `f` on the block. -/
def subfunctionCount (f : (ι → Bool) → α) (Y : Set ι) : ℕ := (Set.range fun ρ y => f (combine Y ρ y)).ncard

/-- Nechiporuk's lower bound, the right-hand side of (4.2). -/
def nechiporukSum {l : ℕ} (f : BooleanFunction ι) (Y : Fin l → Set ι) : ℝ :=
  ∑ i, (√(Real.logb 2 (subfunctionCount f (Y i))) - 1)

/-! ## Products of values -/

/-- The matrix M_r(P, Y) of Definition 5.3, with the entries P(ρ, y₁) ⋯ P(ρ, y_r). Here ρ and the y_j assign all the
variables, which only repeats rows and columns. -/
def productMatrix (P : (ι → Bool) → K) (Y : Set ι) (r : ℕ) : Matrix (ι → Bool) (Fin r → ι → Bool) K :=
  Matrix.of fun ρ y => ∏ j, P (combine Y ρ (y j))

/-- The support of M_r, for a program that computes `f`, is the union of `N` rectangles. -/
def HasCover (f : BooleanFunction ι) (Y : Set ι) (r N : ℕ) : Prop :=
  ∃ (rows : Fin N → Set (ι → Bool)) (columns : Fin N → Set (Fin r → ι → Bool)),
    ∀ ρ y, (∀ j, f (combine Y ρ (y j))) ↔ ∃ i, ρ ∈ rows i ∧ y ∈ columns i

/-- The cover number of M_r. With finitely many variables there is always a cover, with one rectangle for each row. -/
def coverNumber (f : BooleanFunction ι) (Y : Set ι) (r : ℕ) : ℕ := sInf {N | HasCover f Y r N}

open MvPolynomial in
/-- The space 𝒱_r(f, Y) of Definition 9.3. It is spanned by the products of `r` polynomials, each obtained from `f` by
substituting elements of `K` for the variables in `Y`. -/
def productSpace (f : MvPolynomial ι K) (Y : Set ι) (r : ℕ) : Submodule K (MvPolynomial ι K) :=
  Submodule.span K (Set.range fun y : Fin r → ι → K => ∏ j, bind₁ (combine Y X fun i => C (y j i)) f)

/-- The sum Ξ of Proposition 10.1. Up to a constant factor, it is what the rank bound proves with these blocks. -/
def rankSum [Fintype ι] [DecidableEq ι] {l : ℕ} (P : (ι → Bool) → K) (Y : Fin l → Set ι) (r : Fin l → ℕ) : ℝ :=
  ∑ i, Real.logb 2 (productMatrix P (Y i) (r i)).rank / √(r i)

/-- The same sum for the cover number. -/
def coverSum {l : ℕ} (f : BooleanFunction ι) (Y : Fin l → Set ι) (r : Fin l → ℕ) : ℝ :=
  ∑ i, Real.logb 2 (coverNumber f (Y i) (r i)) / √(r i)

/-- The sum Ξ of Proposition 10.3, which plays the same part for polynomials. -/
def dimensionSum {l : ℕ} (f : MvPolynomial ι K) (Y : Fin l → Set ι) (r : Fin l → ℕ) : ℝ :=
  ∑ i, Real.logb 2 (Module.finrank K (productSpace f (Y i) (r i))) / √(r i)

end Nechiporuk
