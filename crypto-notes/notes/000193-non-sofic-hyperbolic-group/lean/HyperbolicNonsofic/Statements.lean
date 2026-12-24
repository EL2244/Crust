import HyperbolicNonsofic.Construction

/-!
# Statements

The results of the introduction come first, and use only `Definitions`. Then come the same results for the explicit
examples of `Construction`, with the main steps on the way. Last come some known facts, which test the definitions.
-/

namespace HyperbolicNonsofic

open Finset

/-! ## The introduction -/

/-- What Theorem 1.1 says of a group `Γ` and an element `ζ`. -/
structure IsCounterexample (Γ : Type) [Group Γ] (ζ : Γ) : Prop where
  hyperbolic : WordHyperbolic Γ
  central : ζ ∈ Subgroup.center Γ
  order_two : orderOf ζ = 2
  mem_of_finiteIndex : ∀ H : Subgroup Γ, H.FiniteIndex → ζ ∈ H
  not_sofic : ¬ Sofic Γ

/-- **Theorem 1.1.** -/
def MainTheorem : Prop := ∃ (Γ : Type) (_ : Group Γ) (ζ : Γ), IsCounterexample Γ ζ

/-- **The title.** Some hyperbolic group is neither residually finite nor sofic. It is finitely presented, and no
subgroup of finite index in it is torsion-free. -/
def NeitherResiduallyFiniteNorSofic : Prop :=
  ∃ (Γ : Type) (_ : Group Γ), WordHyperbolic Γ ∧ ¬ Group.ResiduallyFinite Γ ∧ ¬ Sofic Γ ∧
    Group.IsFinitelyPresented Γ ∧ ∀ H : Subgroup Γ, H.FiniteIndex → ¬ TorsionFree H

/-- Some infinite hyperbolic group has no nontrivial finite quotient. The paper deduces this from Theorem 1.1 by results
of Kapovich and Wise and of Ol'shanskii. Here that step is proved too. -/
def NoFiniteQuotients : Prop :=
  ∃ (Γ : Type) (_ : Group Γ), WordHyperbolic Γ ∧ Infinite Γ ∧ ∀ (F : Type) [Group F] [Finite F] (f : Γ →* F), f = 1

/-- **Theorem 1.2.** Some finite connected complex of dimension two, with a locally CAT(−1) metric, carries a 2-cochain
whose pullback to any finite nonempty cover differs from every coboundary on more than a ninth of the triangles. -/
def CoversTheorem : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (X : AbstractSimplicialComplex V) (φ : Finset V → ZMod 2),
    X.skeleton.Connected ∧ X.HasDimension 2 ∧ X.HasLocallyCATMinusOneMetric ∧ X.FarFromCoboundariesOnCovers φ (1 / 9)

/-! ## The explicit examples -/

/-- The choices in the construction can be made. -/
def ChoicesExist : Prop := (∃ I, IsHalf I) ∧ ∃ T, IsSpanningTree T

/-- Theorem 1.1 holds for `E`, whatever the choices. -/
def TheGroup : Prop := ∀ I T, IsHalf I → IsSpanningTree T → IsCounterexample (E I T) (ζ I T)

/-- The rest of the title's statement holds for `E` too. -/
def TheGroupIsNotResiduallyFinite : Prop :=
  ∀ I T, IsHalf I → IsSpanningTree T → ¬ Group.ResiduallyFinite (E I T) ∧
    Group.IsFinitelyPresented (E I T) ∧ ∀ H : Subgroup (E I T), H.FiniteIndex → ¬ TorsionFree H

/-- Theorem 1.2 holds for `X`, which has `2¹¹²` triangles. -/
def TheComplex : Prop :=
  X.triangles.ncard = 2 ^ 112 ∧ X.skeleton.Connected ∧ X.HasDimension 2 ∧ X.HasLocallyCATMinusOneMetric ∧
    ∀ I, IsHalf I → X.FarFromCoboundariesOnCovers (cochain I) (1 / 9)

/-- In this example the ninth cannot be raised to an eighth, since one triangle in eight is lit. -/
def NearlySharp : Prop := ∀ I, IsHalf I → ¬ X.FarFromCoboundariesOnCovers (cochain I) (1 / 8)

/-- **Lemma 3.3.** The links have girth at least 6, and those of the first type have girth at least 8. -/
def LinkGirths : Prop := ∀ v, 6 ≤ (X.link v).egirth ∧ (v.type = 0 → 8 ≤ (X.link v).egirth)

/-- **Proposition 3.4.** The universal cover of `X` is contractible. (For the curvature see `TheComplex`, which does not
say which metric is meant.) -/
def Aspherical : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (p : M → X.realization), IsCoveringMap p ∧ p.Surjective ∧ ContractibleSpace M

/-- **Proposition 3.4**, continued. `Λ` is the fundamental group of `X`, and is torsion-free and hyperbolic. -/
def TheFundamentalGroup : Prop :=
  ∀ T, IsSpanningTree T →
    (∀ x, Nonempty (Λ T ≃* FundamentalGroup X.realization x)) ∧ TorsionFree (Λ T) ∧ WordHyperbolic (Λ T)

/-- The map that sends each generator `γ e` to `e` makes `E` an extension of `Λ` by `{1, ζ}`. (`TheGroup` adds that `ζ`
is central and has order two, when `I` is half of `K` and `T` is a spanning tree.) -/
def Extension : Prop :=
  ∀ I T, ∃ f : E I T →* Λ T, (∀ e, f (.of (.γ e)) = .of e) ∧ Function.Surjective f ∧ ∀ g, f g = 1 ↔ g = 1 ∨ g = ζ I T

/-- On the universal cover, all the lamps can be put out. It is an infinite simplicial cover `Y` whose space is
contractible and covers that of `X`, by the linear extension `f` of the map on vertices. Its 1-skeleton is hyperbolic,
and every 2-cochain `ψ` on it is a coboundary. -/
def LampsGoOutAtInfinity : Prop :=
  ∃ (W : Type) (_ : DecidableEq W) (Y : AbstractSimplicialComplex W) (p : W → Vertex)
    (f : Y.realization → X.realization), Infinite W ∧ Y.IsCover X p ∧
    (∀ y v, (f y).val v = ∑ᶠ w, if p w = v then y.val w else 0) ∧ IsCoveringMap f ∧ ContractibleSpace Y.realization ∧
    IsHyperbolic Y.skeleton ∧ (∀ ψ, ∃ β, Y.mismatches id ψ β = ∅) ∧ ∀ I, ∃ β, Y.mismatches p (cochain I) β = ∅

/-- **Theorem 6.1.** The permutations `p` describe a cover of the 1-skeleton with sheets `J`, and `β` toggles some of
its edges. Among the `N` lifts of boundaries of triangles, `M` fail to close up and `D` have their lamp on. Then `M + D`
is at least 119/1024 of `N`, a little more than a ninth. -/
def DimensionCount : Prop :=
  ∀ I, IsHalf I → ∀ (J : Type) [Fintype J] [DecidableEq J] (p : Edge → Equiv.Perm J) (β : Edge → J → ZMod 2),
    let N := Fintype.card G * Fintype.card J
    let M := ∑ g, #{j | p (edge g 2) (p (edge g 1) (p (edge g 0) j)) ≠ j}
    let D := ∑ g, #{j | β (edge g 0) j + β (edge g 1) (p (edge g 0) j) +
      β (edge g 2) (p (edge g 1) (p (edge g 0) j)) ≠ φ I g}
    119 * N ≤ 1024 * (M + D)

/-- **Proposition 7.1.** If permutations `τ` and `σ e` satisfy each of the relations (4.1) at all but a fraction 1/200
of the points, then `τ` fixes more than that fraction of the points. (Lean composes permutations from right to left and
the paper from left to right. Inverting them all turns either form into the other.) -/
def ApproximateActions : Prop :=
  ∀ I, IsHalf I → ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W] (τ : Equiv.Perm W) (σ : Edge → Equiv.Perm W),
    let Close (a b : Equiv.Perm W) : Prop := 200 * hammingDist ⇑a ⇑b ≤ Fintype.card W
    Close (τ ^ 2) 1 → (∀ e, Close (τ * σ e) (σ e * τ)) →
    (∀ g, Close (σ (edge g 0) * σ (edge g 1) * σ (edge g 2)) (τ ^ (φ I g).val)) →
    Fintype.card W < 200 * #{w | τ w = w}

/-! ## Tests of the definitions -/

/-- The four-point condition is equivalent to Rips's: each side of a geodesic triangle stays within `δ` of the other
two. -/
def HyperbolicIffSlimTriangles : Prop :=
  ∀ (V : Type) (H : SimpleGraph V), H.Connected → (IsHyperbolic H ↔
    ∃ δ : ℕ, ∀ x y z (a : H.Walk x y) (b : H.Walk y z) (c : H.Walk z x),
      a.length = H.dist x y → b.length = H.dist y z → c.length = H.dist z x →
      ∀ v ∈ a.support, ∃ w ∈ b.support ++ c.support, H.dist v w ≤ δ)

/-- Hyperbolicity does not depend on the finite generating set. -/
def HyperbolicForAllGenerators : Prop :=
  ∀ (Γ : Type) [Group Γ], WordHyperbolic Γ →
    ∀ S : Finset Γ, Subgroup.closure (S : Set Γ) = ⊤ → IsHyperbolic (.mulCayley (S : Set Γ))

/-- Free groups of finite rank are hyperbolic, and `ℤ²` is not. -/
def HyperbolicExamples : Prop :=
  (∀ n, WordHyperbolic (FreeGroup (Fin n))) ∧ ¬ WordHyperbolic (Multiplicative (ℤ × ℤ))

/-- Some authors ask only that the nontrivial elements of `F` move a fraction `c` of the points. That is no weaker, even
if `c` depends on `F`. -/
def SoficAmplification : Prop :=
  ∀ (Γ : Type) [Group Γ],
    (∀ F : Finset Γ, ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (σ : Γ → Equiv.Perm (Fin n)), 0 < n ∧
      (∀ g ∈ F, ∀ h ∈ F, hammingDist ⇑(σ g * σ h) ⇑(σ (g * h)) ≤ ε * n) ∧
      (∀ g ∈ F, g ≠ 1 → c * n ≤ #{w | σ g w ≠ w})) → Sofic Γ

/-- The definition in Pestov's survey (Definition 3.1) is equivalent: the group embeds in a metric ultraproduct of
symmetric groups. This is their product, divided by the subgroup `N` of the families that move a vanishing fraction of
the points along an ultrafilter. -/
def SoficIffUltraproduct : Prop :=
  ∀ (Γ : Type) [Group Γ], Sofic Γ ↔
    ∃ (ι : Type) (U : Ultrafilter ι) (n : ι → ℕ) (N : Subgroup (∀ i, Equiv.Perm (Fin (n i)))) (_ : N.Normal),
      (∀ σ, σ ∈ N ↔ Filter.Tendsto (fun i => (hammingDist ⇑(σ i) id / n i : ℝ)) U (nhds 0)) ∧
      ∃ f : Γ →* (∀ i, Equiv.Perm (Fin (n i))) ⧸ N, Function.Injective f

def ResiduallyFiniteGroupsAreSofic : Prop := ∀ (Γ : Type) [Group Γ], Group.ResiduallyFinite Γ → Sofic Γ

/-- Groups that satisfy Følner's condition are sofic. -/
def AmenableGroupsAreSofic : Prop :=
  ∀ (Γ : Type) [Group Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ],
    (maxFoelner Γ (.count : MeasureTheory.Measure Γ)).NeBot → Sofic Γ

/-- Every triangle has a comparison triangle, so the CAT(−1) inequality constrains them all. -/
def ComparisonTrianglesExist : Prop :=
  ∀ (M : Type) [MetricSpace M] (Δ : MarkedTriangle M), ∃ Δ', Δ.IsComparison Δ'

/-- The hyperbolic plane is CAT(−1), and the Euclidean plane is not even locally CAT(−1). -/
def CATMinusOneExamples : Prop := CATMinusOne UpperHalfPlane ∧ ¬ LocallyCATMinusOne ℂ

/-- Theorem 1.2 misses no finite cover. Every finite-sheeted covering space of a finite complex is the space of a
simplicial cover, and its projection is the linear extension of the map on vertices. -/
def FiniteCoversAreSimplicial : Prop :=
  ∀ (V M : Type) [Fintype V] [DecidableEq V] [TopologicalSpace M] (B : AbstractSimplicialComplex V)
    (f : M → B.realization), IsCoveringMap f → (∀ x, (f ⁻¹' {x}).Finite) →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (Y : AbstractSimplicialComplex W) (p : W → V)
      (e : Y.realization ≃ₜ M), Y.IsCover B p ∧ ∀ y v, (f (e y)).val v = ∑ w with p w = v, y.val w

end HyperbolicNonsofic
