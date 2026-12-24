import Mathlib

/-!
# The notions from topology

CW structures, homotopy equivalences, fundamental groups, covering maps and singular homology are Mathlib's. The one notion
of substance that is defined here is Wall's condition D(2).
-/

noncomputable section

open AlgebraicTopology Topology

namespace RelationGap

/-! ## CW complexes -/

/-- A CW complex: a Hausdorff space with a CW structure. There may be any number of cells, and they are attached along
arbitrary continuous maps. -/
structure CWSpace where
  space : Type
  [topology : TopologicalSpace space]
  [hausdorff : T2Space space]
  [cells : CWComplex (Set.univ : Set space)]

namespace CWSpace

instance : CoeSort CWSpace Type := ⟨space⟩

attribute [instance] topology hausdorff cells

variable (X : CWSpace)

/-- The cells of dimension `n`. -/
abbrev Cell (n : ℕ) : Type := RelCWComplex.cell (Set.univ : Set X) n

/-- The complex has finitely many cells. -/
abbrev IsFinite : Prop := RelCWComplex.Finite (Set.univ : Set X)

/-- The complex has dimension at most `n`. The paper calls it an n-complex. -/
def DimLE (n : ℕ) : Prop := ∀ m > n, IsEmpty (X.Cell m)

end CWSpace

/-! ## The fundamental group and homology -/

variable (X : Type) [TopologicalSpace X]

/-- The space is path-connected, and its fundamental group is isomorphic to Γ. -/
def HasFundamentalGroup (Γ : Type) [Group Γ] : Prop :=
  PathConnectedSpace X ∧ ∃ x, Nonempty (FundamentalGroup X x ≃* Γ)

/-- Hₙ(X; ℤ). -/
abbrev Homology (n : ℕ) : Ab := ((singularHomologyFunctor Ab n).obj (.of ℤ)).obj (.of X)

/-- H₀ and H₁ are infinite cyclic, and the other groups are zero. -/
def HasHomologyOfCircle : Prop :=
  Nonempty (Homology X 0 ≃+ ℤ) ∧ Nonempty (Homology X 1 ≃+ ℤ) ∧ ∀ n ≥ 2, Subsingleton (Homology X n)

/-- Howie's term, for a 2-complex: it is connected, H₂ is zero, and H₁ is torsion-free. -/
def AlmostAcyclic : Prop := PathConnectedSpace X ∧ Subsingleton (Homology X 2) ∧ IsAddTorsionFree (Homology X 1)

/-! ## Wall's condition

Cohomology with local coefficients is defined as in Section 3.H of Hatcher's *Algebraic Topology*. The fundamental group π
of X is identified with the group of deck transformations of the universal cover X̃. For a ℤπ-module M, that is, an abelian
group on which π acts, H*(X; M) is the cohomology of the complex of π-equivariant homomorphisms from the singular chains of
X̃ to M. These definitions are tested in the folder `Examples`. -/

/-- The singular chain complex with integer coefficients. -/
abbrev singularChains : CategoryTheory.Functor TopCat.{0} (ChainComplex Ab ℕ) :=
  (singularChainComplexFunctor Ab).obj (.of ℤ)

/-- A simply connected covering space of X. -/
structure UniversalCover where
  space : Type
  [topology : TopologicalSpace space]
  [simplyConnected : SimplyConnectedSpace space]
  proj : C(space, X)
  isCoveringMap : IsCoveringMap proj

namespace UniversalCover

instance : CoeSort (UniversalCover X) Type := ⟨space⟩

attribute [instance] topology simplyConnected

variable {X} (U : UniversalCover X)

/-- The deck transformations: the homeomorphisms of the cover that lie over the identity of X. -/
def deck : Subgroup (U ≃ₜ U) where
  carrier := {g | ∀ e, U.proj (g e) = U.proj e}
  one_mem' _ := rfl
  mul_mem' g h e := (g _).trans (h e)
  inv_mem' {g} h e := by simpa using (h (g.symm e)).symm

/-- The singular chain complex of the cover. Its n-chains are `U.chains.X n`, and its boundary maps are `U.chains.d`. -/
abbrev chains : ChainComplex Ab ℕ := singularChains.obj (.of U)

variable (M : Type) [AddCommGroup M] [DistribMulAction U.deck M]

/-- The n-cochains of X with local coefficients in M. -/
def cochains (n : ℕ) : Set (U.chains.X n →+ M) :=
  {φ | ∀ (g : U.deck) c, φ ((singularChains.map (TopCat.ofHom (g.1 : C(U, U)))).f n c) = g • φ c}

/-- H³(X; M) = 0: every 3-cocycle is a coboundary. -/
def H3Vanishes : Prop :=
  ∀ φ ∈ U.cochains M 3, (∀ c, φ (U.chains.d 4 3 c) = 0) → ∃ ψ ∈ U.cochains M 2, ∀ c, φ c = ψ (U.chains.d 3 2 c)

end UniversalCover

/-- **Wall's condition D(2).** -/
structure SatisfiesD2 : Prop where
  /-- There is a universal cover, so that the next two clauses cannot hold vacuously. -/
  cover : Nonempty (UniversalCover X)
  /-- Hᵢ(X̃; ℤ) = 0 for all i > 2. -/
  homology (U : UniversalCover X) : ∀ i > 2, Subsingleton (Homology U i)
  /-- H³(X; M) = 0 for every module M over the fundamental group. -/
  cohomology (U : UniversalCover X) (M : Type) [AddCommGroup M] [DistribMulAction U.deck M] : U.H3Vanishes M

end RelationGap
