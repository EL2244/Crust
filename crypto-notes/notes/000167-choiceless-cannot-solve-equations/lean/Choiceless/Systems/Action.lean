import Choiceless.GridFamilies
/-! The action of the group `H` on the sets `A_σ`, and hence on the unknowns and the equations (Section 5.3). -/
namespace Choiceless
open Finset
noncomputable section

variable {p m : ℕ} {σ : Finset (Vertex m)}

theorem restrict_surjective (x : Local p σ) : ∃ r z, restrict σ r z = x :=
  let ⟨r, labels⟩ := Subtype.val_injective.surjective_comp_right x.1
  let ⟨z, values⟩ := Subtype.val_injective.surjective_comp_right x.2
  ⟨r, z, Prod.ext labels values⟩

theorem restrict_eq_iff {r r' : C₂ p m} {z z' : C₁ p m} : restrict σ r z = restrict σ r' z' ↔
    (∀ f : Face m, σ ⊆ f.vertices → r f = r' f) ∧ ∀ e : Edge m, σ ⊆ e.vertices → z e = z' e := by
  simp [restrict, funext_iff]

/-- The action is determined by `smul_restrict`. -/
instance : SMul (H p m) (Local p σ) where
  smul g x :=
    let r := (restrict_surjective x).choose
    let z := (restrict_surjective x).choose_spec.choose
    restrict σ (r + g.b) (z + g.φ + ∂₂ (g.a * r))

/-- **Equation 5.2.** It is well defined because the coefficient of an edge in `∂(a r)` involves only the labels of the
faces that contain the edge. -/
theorem smul_restrict (g : H p m) (r : C₂ p m) (z : C₁ p m) :
    g • restrict σ r z = restrict σ (r + g.b) (z + g.φ + ∂₂ (g.a * r)) := by
  suffices ∀ r' z', restrict σ r' z' = restrict σ r z →
      restrict σ (r' + g.b) (z' + g.φ + ∂₂ (g.a * r')) = restrict σ (r + g.b) (z + g.φ + ∂₂ (g.a * r)) from
    this _ _ (restrict_surjective _).choose_spec.choose_spec
  simp only [restrict_eq_iff, Pi.add_apply, boundary₂_apply, Pi.mul_apply]
  refine fun r' z' ⟨labels, values⟩ => ⟨fun f hf => by rw [labels f hf], fun e he => ?_⟩
  rw [values e he]
  refine congrArg _ (sum_congr rfl fun f _ => ?_)
  by_cases h : e.vertices ⊆ f.vertices
  · rw [labels f (he.trans h)]
  · rw [Face.boundary_eq_zero h, mul_zero, mul_zero]

instance (σ : Finset (Vertex m)) : MulAction (H p m) (Local p σ) where
  one_smul x := by
    obtain ⟨r, z, rfl⟩ := restrict_surjective x
    simp [smul_restrict, H.one_def]
  mul_smul g h x := by
    obtain ⟨r, z, rfl⟩ := restrict_surjective x
    simp only [smul_restrict, H.mul_def, add_mul, mul_add, map_add]
    congr 1 <;> abel

theorem T_smul_restrict (φ : C₁ p m) (r : C₂ p m) (z : C₁ p m) : T φ • restrict σ r z = restrict σ r (z + φ) := by
  simp [smul_restrict, T]

theorem Local.translation_fixes (φ : C₁ p m) (x : Local p σ) :
    T φ • x = x ↔ ∀ e : Edge m, σ ⊆ e.vertices → φ e = 0 := by
  obtain ⟨r, z, rfl⟩ := restrict_surjective x
  simp [T_smul_restrict, restrict_eq_iff]

/-! ## Unions of the sets `A_σ` -/

/-- A union of sets `A_σ` has the properties that the lower bound uses. -/
abbrev GridAtoms.ofCells {ι : Type} (σ : ι → Finset (Vertex m)) (h : ∀ i, ∃ e : Edge m, σ i ⊆ e.vertices) :
    GridAtoms p m (Σ i, Local p (σ i)) where
  toMulAction := inferInstance
  cell x := σ x.1
  exists_edge x := h x.1
  translation_fixes φ x :=
    (sigma_mk_injective (β := fun i => Local p (σ i)) (i := x.1)).eq_iff.trans (Local.translation_fixes φ x.2)

instance : GridAtoms p m (Unknown p m) := .ofCells Edge.vertices fun e => ⟨e, Subset.refl _⟩

instance [NeZero m] : GridAtoms p m (Equation p m) :=
  .ofCells (fun v => {v}) fun v => (exists_edge_at v 0).imp fun _ h => singleton_subset_iff.2 h.2

instance [NeZero m] : GridAtoms p m (Unknown p m ⊕ Equation p m) where
  toMulAction := inferInstance
  cell := Sum.elim cell cell
  exists_edge
    | .inl u => GridAtoms.exists_edge u
    | .inr q => GridAtoms.exists_edge q
  translation_fixes φ
    | .inl u => Sum.inl_injective.eq_iff.trans (GridAtoms.translation_fixes φ u)
    | .inr q => Sum.inr_injective.eq_iff.trans (GridAtoms.translation_fixes φ q)

end
end Choiceless
