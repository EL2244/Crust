import RelationGap.Definitions.Groups
import RelationGap.Definitions.Topology

/-!
# The statements

These are the results of the paper's abstract and introduction, and a few from later sections. All of them are proved, and
nothing is assumed.
-/

open scoped ContinuousMap MatrixGroups

namespace RelationGap

/-! ## The three theorems -/

/-- **Theorem 1.1.** There is a finite connected 3-complex with fundamental group G that satisfies D(2) and is not homotopy
equivalent to any 2-complex, finite or infinite. It has twelve cells and the homology of a circle. -/
def D2Counterexample : Prop :=
  ∃ X : CWSpace, X.IsFinite ∧ X.DimLE 3 ∧ HasFundamentalGroup X G ∧ SatisfiesD2 X ∧
    (∀ Y : CWSpace, Y.DimLE 2 → IsEmpty (X ≃ₕ Y)) ∧
    Nat.card (Σ n, X.Cell n) = 12 ∧ HasHomologyOfCircle X

/-- **Theorem 1.2.** The least number of generators of the ℤG-module R/[R,R] is four, and the least number of normal
generators of R in F is five. -/
def GapOfOne : Prop :=
  IsLeast {n | ∃ s : Fin n → RelationModule R, Submodule.span (MonoidAlgebra ℤ G) (Set.range s) = ⊤} 4 ∧
  IsLeast {n | ∃ r : Fin n → F, Subgroup.normalClosure (Set.range r) = R} 5

/-- **Theorem 1.2, last sentence.** The deficiency of G, the largest excess of generators over relators in a finite
presentation, is zero. -/
def DeficiencyZero : Prop := IsGreatest {d : ℤ | ∃ n m : ℕ, HasPresentation G n m ∧ d = n - m} 0

/-- **Theorem 1.3.** No almost acyclic 2-complex has fundamental group isomorphic to G. -/
def Obstruction : Prop := ∀ Y : CWSpace, Y.DimLE 2 → AlmostAcyclic Y → ¬ HasFundamentalGroup Y G

/-- **The table of the introduction.** Of the three wishes (group G, the homology of a circle, dimension two) any two can be
granted, but not all three. The proof uses the paper's K, L and X, and the entries "no" follow from the last clause. -/
def ThreeWishes : Prop :=
  (∃ K : CWSpace, K.IsFinite ∧ HasFundamentalGroup K G ∧ K.DimLE 2) ∧
  (∃ L : CWSpace, L.IsFinite ∧ HasFundamentalGroup L (F ⧸ N) ∧ HasHomologyOfCircle L ∧ L.DimLE 2) ∧
  (∃ X : CWSpace, X.IsFinite ∧ HasFundamentalGroup X G ∧ HasHomologyOfCircle X) ∧
  ¬ ∃ Y : CWSpace, HasFundamentalGroup Y G ∧ HasHomologyOfCircle Y ∧ Y.DimLE 2

/-! ## The three ingredients -/

/-- **The circular proof** (Section 2.1 and Proposition 3.3). R = N[R,R], so the first four relators generate the relation
module. And yet the fifth relator does not follow from them. -/
def CircularProof : Prop := N ⊔ ⁅R, R⁆ = R ∧ relator 4 ∉ N

/-- **Proposition 5.1 (Howie).** In the fundamental group of an almost acyclic 2-complex, every element of order two lies
in a finitely generated perfect subgroup. -/
def HowiesTower : Prop :=
  ∀ Y : CWSpace, Y.DimLE 2 → AlmostAcyclic Y → ∀ (y : Y) (g : FundamentalGroup Y y), orderOf g = 2 →
    ∃ P : Subgroup (FundamentalGroup Y y), P.FG ∧ Group.IsPerfect P ∧ g ∈ P

/-- **Proposition 6.5.** Every finitely generated perfect subgroup of G is trivial. And yet, as Section 2.3 explains, the
commutator subgroup is perfect and contains a. -/
def PerfectSubgroups : Prop :=
  (∀ P : Subgroup G, P.FG → Group.IsPerfect P → P = ⊥) ∧ Group.IsPerfect (commutator G) ∧ (F.a : G) ∈ commutator G

/-! ## The group -/

/-- **From Proposition 6.2.** The group G is infinite and virtually free, and its element a has order two. -/
def ShapeOfG : Prop := Infinite G ∧ IsVirtuallyFree G ∧ orderOf (F.a : G) = 2

/-- **From Lemma 6.1 and Proposition 6.2.** In G, ⟨a, b⟩ ≅ S₃ and ⟨u, v⟩ ≅ SL₂(𝔽₃). -/
def VertexGroups : Prop :=
  Nonempty (Subgroup.closure ({(F.a : G), (F.b : G)} : Set G) ≃* Equiv.Perm (Fin 3)) ∧
  Nonempty (Subgroup.closure ({(F.u : G), (F.v : G)} : Set G) ≃* SL(2, ZMod 3))

/-- **From Lemma 3.2.** The abelianization of G is infinite cyclic. -/
def AbelianizationOfG : Prop := Nonempty (Abelianization G ≃* Multiplicative ℤ)

/-- **Remark 7.1.** G has a presentation on three generators for which the two least numbers are two and three. -/
def GapWithThreeGenerators : Prop :=
  ∃ (R₃ : Subgroup (FreeGroup (Fin 3))) (_ : R₃.Normal), Nonempty (_ ⧸ R₃ ≃* G) ∧
    IsLeast {n | ∃ s : Fin n → RelationModule R₃, Submodule.span (MonoidAlgebra ℤ (_ ⧸ R₃)) (Set.range s) = ⊤} 2 ∧
    IsLeast {n | ∃ r : Fin n → FreeGroup (Fin 3), Subgroup.normalClosure (Set.range r) = R₃} 3

end RelationGap
