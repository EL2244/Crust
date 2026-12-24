import FourSphere.Definitions.Knots
import FourSphere.Definitions.Smooth
import Shared.Complexity.Definitions.Partrec
import Shared.Complexity.Definitions.WordProblem

/-!
# No algorithm recognizes the 4-sphere: the statements

Algorithms are Mathlib's partial recursive functions. They read and write a complex as its finite set of faces. A finitely
presented group `Q` is given by its number `n` of generators and a list of relators, and `wordProblem relators` is the set of
words that equal 1 in `Q`.
-/
namespace FourSphere

open Complexity (ComputableFrom wordProblem)
open scoped ContinuousMap Manifold ContDiff

open Classical in
/-- Some algorithm, given `input x`, decides whether `x ∈ S`. It is promised such an input: on any other it may do
anything, and need not halt. -/
def DecidableFrom {ι α : Type} [Primcodable α] (input : ι → α) (S : Set ι) : Prop :=
  ComputableFrom input fun x => decide (x ∈ S)

/-- Words in `n` generators and their inverses. -/
abbrev Word (n : ℕ) : Type := List (Fin n × Bool)

/-- The group contains a free group of rank 2. -/
def ContainsFreeGroup (G : Type) [Group G] : Prop := ∃ f : FreeGroup (Fin 2) →* G, Function.Injective f

/-- The group has finitely many generators, and no algorithm decides whether a word in them equals 1. -/
def HasUnsolvableWordProblem (G : Type) [Group G] : Prop :=
  ∃ (n : ℕ) (g : Fin n → G), Subgroup.closure (Set.range g) = ⊤ ∧ ¬ComputablePred fun w : Word n => FreeGroup.lift g (.mk w) = 1

/-! ## Manifolds -/

/-- **Theorem 1.1.** For every finitely presented group, an algorithm turns a word `w` into a triangulated homology
4-sphere, which is the standard sphere if `w = 1`, and otherwise has a free group of rank 2 in its fundamental group. -/
def SphereReduction : Prop :=
  ∀ (n : ℕ) (relators : List (Word n)), ∃ M : Word n → TriangulatedManifold 4, Computable (fun w => (M w).1.faces) ∧ ∀ w,
    (M w).1.HasHomologyOfSphere 4 ∧
    (w ∈ wordProblem relators → PLHomeomorphic (M w).1.space (standardSphere 4)) ∧
    (w ∉ wordProblem relators → ∃ x, ContainsFreeGroup (FundamentalGroup (M w).1.space x))

/-- No algorithm decides whether a triangulated 4-manifold is PL homeomorphic to the space `N`, none decides whether it is
homeomorphic to `N`, and none decides whether it is homotopy equivalent to `N`. -/
def Unrecognizable (N : Set (ℕ → ℝ)) : Prop :=
  ¬DecidableFrom (·.1.faces) {M : TriangulatedManifold 4 | PLHomeomorphic M.1.space N} ∧
  ¬DecidableFrom (·.1.faces) {M : TriangulatedManifold 4 | Nonempty (M.1.space ≃ₜ N)} ∧
  ¬DecidableFrom (·.1.faces) {M : TriangulatedManifold 4 | Nonempty (M.1.space ≃ₕ N)}

/-- **No algorithm recognizes the 4-sphere.** -/
def SphereUnrecognizable : Prop := Unrecognizable (standardSphere 4)

/-- **No algorithm recognizes the round 4-sphere, either smoothly or topologically.** -/
def RoundSphereUnrecognizable : Prop :=
  ¬DecidableFrom (·.1.faces) {M : TriangulatedManifold 4 | IsSmoothing 4 RoundSphere M.1.space} ∧
  ¬DecidableFrom (·.1.faces) {M : TriangulatedManifold 4 | Nonempty (M.1.space ≃ₜ RoundSphere)}

/-- **Corollary 1.2.** No closed connected PL 4-manifold can be recognized. -/
def NoManifoldRecognizable : Prop := ∀ N : TriangulatedManifold 4, Unrecognizable N.1.space

/-- **Corollary 1.2, for diffeomorphism.** Let `N'` be a closed connected PL 4-manifold `N` with a compatible smooth structure.
No algorithm decides whether a triangulated 4-manifold, with a compatible smooth structure, is diffeomorphic to `N'`. -/
def NoSmoothManifoldRecognizable : Prop :=
  ∀ (N : TriangulatedManifold 4) (N' : Type) [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N']
    [IsManifold (𝓡 4) ∞ N'], IsSmoothing 4 N' N.1.space →
    ¬DecidableFrom (·.1.faces) {M : TriangulatedManifold 4 | IsSmoothing 4 N' M.1.space}

/-- **Corollary 1.2, for every sense of "the same"** that lies between PL homeomorphism and homotopy equivalence. -/
def NoManifoldRecognizableInAnySense : Prop :=
  ∀ (N : TriangulatedManifold 4) (same : Set (TriangulatedManifold 4)),
    (∀ M, PLHomeomorphic M.1.space N.1.space → M ∈ same) → (∀ M ∈ same, Nonempty (M.1.space ≃ₕ N.1.space)) →
    ¬DecidableFrom (·.1.faces) same

/-- **Corollary 7.3.** No computable function of the number of simplices bounds the number of bistellar moves that turn a
PL triangulation of `S⁴` into the boundary of the 5-simplex. (That some number of moves suffices is Pachner's theorem,
which is neither proved nor used here.) -/
def NoComputableBoundOnMoves : Prop :=
  ¬∃ f : ℕ → ℕ, Computable f ∧ ∀ M : TriangulatedManifold 4, PLHomeomorphic M.1.space (standardSphere 4) →
    M.1.WithinMoves (f M.1.faces.card) (.simplexBoundary 5)

/-- **Corollary 7.4.** No algorithm decides whether a 5-dimensional complex is a PL manifold, and none decides whether it
is a topological manifold. Both are without boundary. -/
def FiveManifoldsUnrecognizable : Prop :=
  ¬DecidableFrom (·.1.faces) {K : {K : SimplicialComplex // K.HasDimension 5} | IsPLManifold 5 K.1.space} ∧
  ¬DecidableFrom (·.1.faces) {K : {K : SimplicialComplex // K.HasDimension 5} |
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 5)) K.1.space)}

/-- **Corollary 7.4, for every sense of "manifold"** that lies between a PL manifold without boundary and a topological
manifold that may have a boundary. -/
def FiveManifoldsUnrecognizableInAnySense : Prop :=
  ∀ manifolds : Set {K : SimplicialComplex // K.HasDimension 5}, (∀ K, IsPLManifold 5 K.1.space → K ∈ manifolds) →
    (∀ K ∈ manifolds, Nonempty (ChartedSpace (EuclideanHalfSpace 5) K.1.space)) → ¬DecidableFrom (·.1.faces) manifolds

/-! ## Knots -/

/-- **Theorem 1.3.** For every finitely presented group, an algorithm turns a word `w` into a 2-knot, which is unknotted if
`w = 1`, and otherwise has a free group of rank 2 in its group. -/
def UnknotReduction : Prop :=
  ∀ (n : ℕ) (relators : List (Word n)), ∃ K : Word n → TwoKnot, Computable (fun w => (K w).1.data) ∧ ∀ w,
    (w ∈ wordProblem relators → (K w).1.IsUnknotted) ∧
    (w ∉ wordProblem relators → ∃ x, ContainsFreeGroup (FundamentalGroup (K w).1.complement x))

/-- **No algorithm decides whether a 2-knot is unknotted,** whether this means that it bounds a cube in one chart or that it
bounds a locally flat PL ball. -/
def UnknotUnrecognizable : Prop :=
  ¬DecidableFrom (·.1.data) {K : TwoKnot | K.1.IsUnknotted} ∧ ¬DecidableFrom (·.1.data) {K : TwoKnot | K.1.BoundsBall}

/-- **The same, for every sense of "unknotted"** that lies between bounding a cube in one chart and having a commutative group.
That the smoothing of the knot bounds a smooth 3-ball is one such sense, by a theorem of Wall, which is neither proved nor
used here. -/
def UnknotUnrecognizableInAnySense : Prop :=
  ∀ unknots : Set TwoKnot, (∀ K, K.1.IsUnknotted → K ∈ unknots) →
    (∀ K ∈ unknots, ∀ x, IsMulCommutative (FundamentalGroup K.1.complement x)) → ¬DecidableFrom (·.1.data) unknots

/-- **Theorem 1.4.** There is a 2-knot whose group has unsolvable word problem. -/
def KnotWithUnsolvableWordProblem : Prop :=
  ∃ (K : TwoKnot) (x : K.1.complement), HasUnsolvableWordProblem (FundamentalGroup K.1.complement x)

end FourSphere
