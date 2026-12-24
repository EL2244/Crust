import Shared.Algebra.Representations.Basic

/-! # Unitary matrices and abstract representations

Characters, fixed vectors, irreducibility and intertwiners of a `UnitaryRep` are those of the `Representation` that it
defines. Conversely, every complex representation of a finite group in finite dimension has a basis in which it is unitary.
The two notions of equivalence agree by `equivalent_iff_nonempty_equiv`, in `Decomposition`. -/

noncomputable section

open Finset Matrix Module

namespace UnitaryRep

variable {G m n : Type*} [Group G] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  (σ : UnitaryRep G m) (ρ : UnitaryRep G n)

/-- A unitary representation is a homomorphism to the unitary group. -/
def equivMonoidHom : UnitaryRep G n ≃ (G →* unitaryGroup n ℂ) where
  toFun ρ := ⟨⟨fun g => ⟨ρ g, ρ.mem_unitaryGroup g⟩, Subtype.ext (map_one ρ)⟩, fun g h => Subtype.ext (map_mul ρ g h)⟩
  invFun f := ⟨fun g => f g, by simp, by simp, fun g => congrArg Subtype.val (map_inv f g)⟩

@[simp] theorem toRepresentation_apply (g : G) (v : n → ℂ) : ρ.toRepresentation g v = ρ g *ᵥ v := rfl

@[simp] theorem character_toRepresentation : ρ.toRepresentation.character = ρ.character :=
  funext fun g => trace_toLin'_eq (ρ g)

theorem invariants_toRepresentation : ρ.toRepresentation.invariants = ρ.invariants := rfl

variable {ρ} in
theorem isIrreducible_toRepresentation : ρ.toRepresentation.IsIrreducible ↔ ρ.IsIrreducible := by
  constructor
  · intro h
    refine ⟨not_isEmpty_iff.1 fun _ => bot_ne_top (α := Subrepresentation ρ.toRepresentation)
      (Subrepresentation.ext (Subsingleton.elim _ _)), fun W hW => ?_⟩
    exact (h.eq_bot_or_eq_top ⟨W, hW⟩).imp (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)
  · intro h
    have := h.nonempty
    have : Nontrivial (Subrepresentation ρ.toRepresentation) :=
      ⟨⊥, ⊤, fun e => bot_ne_top (α := Submodule ℂ (n → ℂ)) (congrArg Subrepresentation.toSubmodule e)⟩
    exact ⟨fun W => (h.eq_bot_or_eq_top W.1 W.2).imp (fun e => Subrepresentation.ext e) fun e => Subrepresentation.ext e⟩

/-- The intertwining matrices are the matrices of the intertwining maps. -/
def intertwinersEquiv : intertwiners σ ρ ≃ₗ[ℂ] σ.toRepresentation.IntertwiningMap ρ.toRepresentation where
  toFun T := ⟨toLin' T.1, fun g => (toLin'_mul T.1 (σ g)).symm.trans
    ((congrArg toLin' (T.2 g).symm).trans (toLin'_mul (ρ g) T.1))⟩
  invFun f := ⟨LinearMap.toMatrix' f.toLinearMap, fun g => toLin'.injective <| by
    rw [toLin'_mul, toLin'_mul, toLin'_toMatrix']
    exact (f.2 g).symm⟩
  map_add' S T := Representation.IntertwiningMap.ext (map_add toLin' S.1 T.1)
  map_smul' c T := Representation.IntertwiningMap.ext (map_smul toLin' c T.1)
  left_inv T := Subtype.ext (LinearMap.toMatrix'_toLin' T.1)
  right_inv f := Representation.IntertwiningMap.ext (toLin'_toMatrix' f.toLinearMap)

theorem multiplicity_eq_finrank_intertwiningMap :
    multiplicity σ ρ = finrank ℂ (σ.toRepresentation.IntertwiningMap ρ.toRepresentation) :=
  (intertwinersEquiv σ ρ).finrank_eq

open scoped ComplexOrder MatrixOrder in
/-- **Weyl's unitary trick.** A representation of a finite group is unitary for the average of any inner product. -/
theorem _root_.Representation.exists_unitaryRep [Finite G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (τ : Representation ℂ G V) :
    ∃ ρ : UnitaryRep G (Fin (finrank ℂ V)), Nonempty (τ.Equiv ρ.toRepresentation) := by
  have := Fintype.ofFinite G
  have b := finBasis ℂ V
  generalize finrank ℂ V = d at b ⊢
  obtain ⟨A, hA⟩ : ∃ A : G →* Matrix (Fin d) (Fin d) ℂ, ∀ g v, A g *ᵥ b.equivFun v = b.equivFun (τ g v) :=
    ⟨.comp (LinearMap.toMatrixAlgEquiv b).toMonoidHom τ, fun g v => (τ g).toMatrix_mulVec_repr b b v⟩
  have hP : (∑ g, (A g)ᴴ * A g).PosDef := posDef_sum univ_nonempty fun g _ =>
    .conjTranspose_mul_self _ (mulVec_injective_of_isUnit ((Group.isUnit g).map A))
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin d) (Fin d) ℂ, ∑ g, (A g)ᴴ * A g = Bᴴ * B :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hP.posSemidef.nonneg
  have hunit : IsUnit B := isUnit_of_mul_isUnit_right (hB ▸ hP.isUnit)
  obtain ⟨C, hBC, hCB⟩ := isUnit_iff_exists.1 hunit
  have hinv (g : G) : (A g)ᴴ * (Bᴴ * B) = Bᴴ * B * A g⁻¹ := by
    rw [← hB, Matrix.mul_sum, Matrix.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    change _ = (A (h * g))ᴴ * A (h * g) * _
    rw [mul_assoc, ← map_mul A, mul_inv_cancel_right, map_mul A, conjTranspose_mul, mul_assoc]
  refine ⟨⟨fun g => B * A g * C, by simpa, fun g h => ?_, fun g => ?_⟩,
    ⟨Representation.IntertwiningMap.ofBijective ⟨toLin' B ∘ₗ b.equivFun.toLinearMap, fun g => LinearMap.ext fun v => ?_⟩
      (Function.Bijective.comp (g := B.mulVec)
        ⟨mulVec_injective_of_isUnit hunit, mulVec_surjective_iff_isUnit.2 hunit⟩ b.equivFun.bijective)⟩⟩
  · simp only [map_mul A, mul_assoc]
    rw [← mul_assoc C, hCB, one_mul]
  · have h := congrArg (Cᴴ * · * C) (hinv g)
    simp only [mul_assoc, hBC, mul_one, conjTranspose_mul] at h ⊢
    rw [h, ← mul_assoc Cᴴ, ← conjTranspose_mul, hBC, conjTranspose_one, one_mul]
  · change B *ᵥ b.equivFun (τ g v) = (B * A g * C) *ᵥ B *ᵥ b.equivFun v
    rw [← hA, mulVec_mulVec, mulVec_mulVec, mul_assoc _ C, hCB, mul_one]

end UnitaryRep
