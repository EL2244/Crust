import Mathlib
import Shared.Algebra.Graphs.MultigraphDefs
import Shared.Algebra.Graphs.PlanarDefs

/-!
# Definitions

Simple graphs, polynomials, determinants and permanents are Mathlib's. Multigraphs and planarity come from the two shared
files imported above. This file adds the paper's own vocabulary.
-/

noncomputable section

open Finset MvPolynomial

namespace List123

variable {K V E ι σ : Type*}

/-! ## Weights on edges -/

/-- Every edge has an end at which it meets another edge. -/
def NoIsolatedEdge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v, G.Adj u v → 2 ≤ G.degree u ∨ 2 ≤ G.degree v

/-- The total weight of the edges that meet at `v`, when each edge `e` has the weight `y e`. -/
def vertexSum [Fintype V] [AddCommMonoid K] (G : SimpleGraph V) [DecidableRel G.Adj] (y : Sym2 V → K) (v : V) : K :=
  ∑ w ∈ G.neighborFinset v, y s(v, w)

/-- The same for a hypergraph, which is given by the set of vertices `H e` of each edge `e`. Edges may be repeated, which
Mathlib's `Hypergraph` does not allow. -/
def hyperSum [DecidableEq V] [Fintype E] [AddCommMonoid K] (H : E → Finset V) (y : E → K) (v : V) : K :=
  ∑ e with v ∈ H e, y e

/-! ## Orientations and labels on vertices -/

/-- `D` is `G` with a direction chosen for each edge. An edge of `D` points from its tail to its head. -/
def IsOrientation (D G : Multigraph V E) : Prop := ∀ e, D.ends e = G.ends e

/-- The number of edges that leave `v`. -/
def outDegree [DecidableEq V] [Fintype E] (D : Multigraph V E) (v : V) : ℕ := #{e | D.tail e = v}

/-- The labels `y` give adjacent vertices different sums over their neighbors. -/
def IsAdditiveColoring [Fintype V] [AddCommMonoid K] (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → K) : Prop :=
  ∀ u v, G.Adj u v → ∑ w ∈ G.neighborFinset u, y w ≠ ∑ w ∈ G.neighborFinset v, y w

/-! ## Splitting a square matrix -/

variable [Field K]

/-- Some generalized diagonal of `A`, with one position in each row and each column, has no zero on it. -/
def HasNonzeroDiagonal (A : Matrix ι ι K) : Prop := ∃ π : Equiv.Perm ι, ∀ j, A j (π j) ≠ 0

/-- The rows and the columns of `A` can be reordered, independently, so that the upper left `k × k` block has nonzero
determinant and the lower right `l × l` block, which is all that remains, has nonzero permanent. Either may be empty. -/
def Splits (A : Matrix ι ι K) : Prop :=
  ∃ (k l : ℕ) (rows cols : Fin k ⊕ Fin l ≃ ι),
    (A.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)).det ≠ 0 ∧
    (A.submatrix (rows ∘ Sum.inr) (cols ∘ Sum.inr)).permanent ≠ 0

/-- Some square submatrix that uses all the rows of `A` has nonzero permanent. -/
def HasFullPermanentRank [Fintype ι] [DecidableEq ι] (A : Matrix ι σ K) : Prop :=
  ∃ cols : ι ↪ σ, (A.submatrix id cols).permanent ≠ 0

/-! ## The rows of a matrix as linear forms

There is a variable for each column `i : σ`, and a form for each row `j : ι`. Its value at the point `y` is `A j ⬝ᵥ y`. -/

/-- The form `ℓ_j`, as the polynomial `∑ i, A j i • X i`. -/
abbrev rowForm [Fintype σ] (A : Matrix ι σ K) (j : ι) : MvPolynomial σ K := A.toMvPolynomial j

open Classical in
/-- `N(J)`: the variables that occur in at least one of the forms `J`. -/
def occurring [Fintype σ] (A : Matrix ι σ K) (J : Finset ι) : Finset σ := {i | ∃ j ∈ J, A j i ≠ 0}

/-- Some monomial that divides `y ^ c` has a nonzero coefficient in `p`. -/
def HasMonomialDividing (p : MvPolynomial σ K) (c : σ → ℕ) : Prop := ∃ d, p.coeff d ≠ 0 ∧ ∀ i, d i ≤ c i

/-- The number of spare values of the variables in the forms `J`, when the variable `i` has the list `L i`. -/
def spareValues [Fintype σ] (A : Matrix ι σ K) (L : σ → Finset K) (J : Finset ι) : ℕ :=
  ∑ i ∈ occurring A J, (#(L i) - 1)

/-- Some choice from the lists `L` meets all the conditions `ℓ_j ≠ α j`. -/
def CanBeMet [Fintype σ] (A : Matrix ι σ K) (α : ι → K) (L : σ → Finset K) : Prop :=
  ∃ y : σ → K, (∀ i, y i ∈ L i) ∧ ∀ j, A j ⬝ᵥ y ≠ α j

end List123
