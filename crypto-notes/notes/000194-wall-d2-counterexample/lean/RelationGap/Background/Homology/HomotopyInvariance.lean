import RelationGap.Background.Homology.AcyclicModels

/-!
# Homotopy invariance of homology

Mathlib shows that homotopic maps agree on homology. We need this for maps of pairs as well.
-/

noncomputable section

open Set

namespace RelationGap

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- Homotopic maps of pairs send a relative cycle to homologous cycles. -/
theorem homotopy_invariance {A B : Set X} {A' B' : Set Y} {f g : C(X, Y)} (H : C(I × X, Y))
    (hH : ∀ x, H (0, x) = f x ∧ H (1, x) = g x) (hB : ∀ t, ∀ b ∈ B, H (t, b) ∈ B') (hA : ∀ t, ∀ a ∈ A, H (t, a) ∈ A')
    {z : Chain X n} (hz : z ∈ relCycles B A n) : Chain.map g z - Chain.map f z ∈ relBoundaries B' A' n := by
  obtain rfl : H.curry 0 = f := ContinuousMap.ext fun x => (hH x).1
  obtain rfl : H.curry 1 = g := ContinuousMap.ext fun x => (hH x).2
  have := CuttingRule.ends_mem_relBoundaries
    ⟨Δ.self, fun _ => Δ.self_mem_affineChains, rfl, fun _ => (substitute_self _).symm⟩ H hB hA hz
  rwa [CuttingRule.ends_apply, substitute_self] at this

open CategoryTheory AlgebraicTopology in
/-- Homotopy equivalent spaces have isomorphic homology groups. -/
theorem homology_equiv_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Nonempty (Homology X n ≃+ Homology Y n) := by
  let H : TopCat.{0} ⥤ Ab := (singularHomologyFunctor Ab n).obj (.of ℤ)
  have inverse {X Y : TopCat} (f : X ⟶ Y) (g : Y ⟶ X) (h : TopCat.Homotopy (f ≫ g) (𝟙 X)) : H.map f ≫ H.map g = 𝟙 _ := by
    rw [← H.map_comp, ← H.map_id]
    exact h.congr_homologyMap_singularChainComplexFunctor _ n
  exact ⟨Iso.addCommGroupIsoToAddEquiv ⟨H.map (TopCat.ofHom e.toFun), H.map (TopCat.ofHom e.invFun),
    inverse _ _ e.left_inv.some, inverse _ _ e.right_inv.some⟩⟩

end RelationGap
