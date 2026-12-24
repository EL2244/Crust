import FourSphere.Definitions.PiecewiseLinear

/-!
# Simplicial complexes and triangulated manifolds
-/
noncomputable section

namespace FourSphere

/-- A finite simplicial complex, with natural numbers as its vertices. Unlike Mathlib's `PreAbstractSimplicialComplex`, it
is finite data, which an algorithm can receive, and the empty set counts as a face. -/
@[ext] structure SimplicialComplex where
  faces : Finset (Finset ℕ)
  down_closed : ∀ σ ∈ faces, ∀ τ ⊆ σ, τ ∈ faces

namespace SimplicialComplex

variable (K L : SimplicialComplex)

/-- The geometric realization `|K|`. A point is given by its barycentric coordinates. -/
def space : Set (ℕ → ℝ) := {x | ∃ σ ∈ K.faces, (∀ v, 0 ≤ x v) ∧ (∀ v ∉ σ, x v = 0) ∧ ∑ v ∈ σ, x v = 1}

/-- The largest face of `K` is an `n`-simplex. -/
def HasDimension (n : ℕ) : Prop := (∀ σ ∈ K.faces, σ.card ≤ n + 1) ∧ ∃ σ ∈ K.faces, σ.card = n + 1

/-- The complexes differ only in the names of their vertices. -/
def Isomorphic : Prop := ∃ π : Equiv.Perm ℕ, ∀ σ, σ ∈ K.faces ↔ σ.image π ∈ L.faces

/-- The boundary of the `n`-simplex: the proper subsets of `{0, …, n}`. -/
def simplexBoundary (n : ℕ) : SimplicialComplex where
  faces := (Finset.range (n + 1)).powerset.filter (·.card ≤ n)
  down_closed σ hσ τ h := by
    simp only [Finset.mem_filter, Finset.mem_powerset] at hσ ⊢
    exact ⟨h.trans hσ.1, (Finset.card_le_card h).trans hσ.2⟩

/-! ## Homology -/

/-- The complex as a simplicial set: a `k`-simplex is a sequence `v₀ ≤ … ≤ vₖ` of vertices that span a face. -/
def simplicialSet : (CategoryTheory.nerve ℕ).Subcomplex where
  obj _ := {v | Finset.univ.image v.obj ∈ K.faces}
  map _ v hv := K.down_closed _ hv _ <| Finset.image_subset_iff.2 fun _ _ => Finset.mem_image_of_mem v.obj (Finset.mem_univ _)

/-- The simplicial homology group `Hₖ(K; ℤ)`. -/
def homology (k : ℕ) : AddCommGrpCat := K.simplicialSet.toSSet.homology (.of ℤ) k

/-- The complex has the homology of `Sⁿ`, where `n ≥ 1`: it is `ℤ` in dimensions `0` and `n`, and zero in all others. -/
def HasHomologyOfSphere (n : ℕ) : Prop :=
  Nonempty (K.homology 0 ≃+ ℤ) ∧ Nonempty (K.homology n ≃+ ℤ) ∧ ∀ k ≠ 0, k ≠ n → Subsingleton (K.homology k)

/-! ## Bistellar moves -/

/-- The complex `L` comes from `K` by a bistellar move: the link of a face `A` is the boundary of a simplex `B` that is not a
face, and `A ∗ ∂B` is replaced by `∂A ∗ B`. -/
def BistellarMove : Prop := ∃ A B : Finset ℕ, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ B ∉ K.faces ∧
  (∀ σ, A ⊆ σ → (σ ∈ K.faces ↔ σ ⊂ A ∪ B)) ∧
  ∀ σ, σ ∈ L.faces ↔ (σ ∈ K.faces ∧ ¬A ⊆ σ) ∨ (B ⊆ σ ∧ σ ⊂ A ∪ B)

/-- At most `n` bistellar moves turn `K` into a copy of `L`. -/
def WithinMoves : ℕ → SimplicialComplex → SimplicialComplex → Prop
  | 0, K, L => Isomorphic K L
  | n + 1, K, L => Isomorphic K L ∨ ∃ K', BistellarMove K K' ∧ WithinMoves n K' L

end SimplicialComplex

/-- **The standard sphere** `Sⁿ` is the boundary of the `(n + 1)`-simplex. -/
def standardSphere (n : ℕ) : Set (ℕ → ℝ) := (SimplicialComplex.simplexBoundary (n + 1)).space

/-- **A triangulated manifold** is a finite simplicial complex that is a closed connected PL manifold. -/
abbrev TriangulatedManifold (n : ℕ) : Type := {K : SimplicialComplex // IsPLManifold n K.space ∧ IsPathConnected K.space}

end FourSphere
