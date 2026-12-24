import Shared.Algebra.Representations.ToRepresentation
import Shared.LinearAlgebra.Orthonormal

/-! # Schur's lemma -/

noncomputable section

open Finset Matrix Module
open scoped ComplexOrder

namespace UnitaryRep

variable {G l m n : Type*} [Group G] [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {τ : UnitaryRep G l} {σ : UnitaryRep G m} {ρ : UnitaryRep G n} {T : Matrix n m ℂ}

/-- An invariant subspace carries a representation, written in an orthonormal basis `V` of the subspace. -/
theorem IsInvariant.exists_rep {W : Submodule ℂ (n → ℂ)} (hW : ρ.IsInvariant W) :
    ∃ σ : UnitaryRep G (Fin (finrank ℂ W)), ∃ V ∈ intertwiners σ ρ, Vᴴ * V = 1 ∧ LinearMap.range V.mulVecLin = W := by
  obtain ⟨V, hV, hr⟩ := exists_isometry_range_eq W (Fintype.card_fin _)
  have key (g) : V * (Vᴴ * (ρ g * V)) = ρ g * V := ext_iff_mulVec.2 fun v => by
    obtain ⟨w, hw⟩ : ∃ w, V *ᵥ w = ρ g *ᵥ V *ᵥ v := hr.ge (hW g _ (hr.le ⟨v, rfl⟩))
    simp only [← mulVec_mulVec]
    rw [← hw, mulVec_mulVec w, hV, one_mulVec]
  refine ⟨⟨fun g => Vᴴ * (ρ g * V), by simpa, fun g h => ?_, fun g => ?_⟩, V, fun g => (key g).symm, hV, hr⟩
  · simp only [map_mul ρ, Matrix.mul_assoc, key]
  · simp [apply_inv, Matrix.mul_assoc]

/-- **Schur's lemma.** A matrix that commutes with an irreducible representation is a scalar. -/
theorem IsIrreducible.exists_eq_smul_one (hρ : ρ.IsIrreducible) {A : Matrix n n ℂ} (hA : A ∈ intertwiners ρ ρ) :
    ∃ c : ℂ, A = c • 1 := by
  have := isIrreducible_toRepresentation.2 hρ
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2
    (intertwinersEquiv ρ ρ ⟨A, hA⟩)
  refine ⟨c, ext_iff_mulVec.2 fun v => ?_⟩
  rw [smul_mulVec, one_mulVec]
  exact (DFunLike.congr_fun hc v).symm

theorem IsIrreducible.eq_trace_smul_one (hρ : ρ.IsIrreducible) {A : Matrix n n ℂ} (hA : A ∈ intertwiners ρ ρ) :
    A = (A.trace / Fintype.card n) • 1 := by
  obtain ⟨c, rfl⟩ := hρ.exists_eq_smul_one hA
  simp [hρ.card_pos.ne']

/-- The converse of Schur's lemma. -/
theorem isIrreducible_of_forall_eq_smul_one [Nonempty n] (h : ∀ A ∈ intertwiners ρ ρ, ∃ c : ℂ, A = c • 1) :
    ρ.IsIrreducible := by
  refine ⟨‹_›, fun W hW => ?_⟩
  obtain ⟨σ, V, hV, hiso, hr⟩ := hW.exists_rep
  obtain ⟨c, hc⟩ := h _ (mul_mem_intertwiners hV (conjTranspose_mem_intertwiners hV))
  rcases eq_or_ne c 0 with rfl | h0
  · have : V = 0 := by rw [← Matrix.mul_one V, ← hiso, ← Matrix.mul_assoc, hc, zero_smul, Matrix.zero_mul]
    exact .inl (hr.symm.trans (by simp [this]))
  · refine .inr (eq_top_iff.2 fun v _ => hr.le ⟨Vᴴ *ᵥ c⁻¹ • v, ?_⟩)
    rw [mulVecLin_apply, mulVec_mulVec, hc, smul_mulVec, one_mulVec, smul_inv_smul₀ h0]

/-- A nonzero intertwiner from an irreducible representation is an isometry, up to a scalar. -/
theorem IsIrreducible.exists_smul_isometry (hσ : σ.IsIrreducible) (hT : T ∈ intertwiners σ ρ) (h0 : T ≠ 0) :
    ∃ c : ℂ, (c • T)ᴴ * (c • T) = 1 := by
  obtain ⟨a, ha⟩ := hσ.exists_eq_smul_one (mul_mem_intertwiners (conjTranspose_mem_intertwiners hT) hT)
  obtain ⟨i⟩ := hσ.nonempty
  have hpos : 0 < a := lt_of_le_of_ne (by simpa [ha] using (posSemidef_conjTranspose_mul_self T).diag_nonneg (i := i))
    fun h => h0 (conjTranspose_mul_self_eq_zero.1 (by rw [ha, ← h, zero_smul]))
  obtain ⟨hre, him⟩ := Complex.lt_def.1 hpos
  have hs : a = (√a.re : ℝ) * (√a.re : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hre.le]
    exact Complex.ext rfl him.symm
  have hne : ((√a.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hre).ne'
  generalize √a.re = s at hs hne
  refine ⟨(s : ℂ)⁻¹, ?_⟩
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, ha, hs, smul_smul, smul_smul]
  simp [mul_assoc, hne]

/-- **Schur's lemma.** Every intertwiner between inequivalent irreducible representations is zero. -/
theorem IsIrreducible.eq_zero_of_not_equivalent (hσ : σ.IsIrreducible) (hρ : ρ.IsIrreducible) (h : ¬σ.Equivalent ρ)
    (hT : T ∈ intertwiners σ ρ) : T = 0 := by
  by_contra h0
  obtain ⟨a, hU⟩ := hσ.exists_smul_isometry hT h0
  have hmem := Submodule.smul_mem _ a hT
  generalize a • T = U at hU hmem
  obtain ⟨c, hc⟩ := hρ.exists_eq_smul_one (mul_mem_intertwiners hmem (conjTranspose_mem_intertwiners hmem))
  have h1 : Uᴴ * (U * Uᴴ) * U = 1 := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul, hU]
  rw [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU] at h1
  obtain ⟨i⟩ := hσ.nonempty
  obtain rfl : c = 1 := by simpa using congrFun₂ h1 i i
  exact h ⟨U, hmem, hU, by rw [hc, one_smul]⟩

theorem Equivalent.isIrreducible (h : σ.Equivalent ρ) (hσ : σ.IsIrreducible) : ρ.IsIrreducible := by
  have : Nonempty n := Fintype.card_pos_iff.1 (h.card_eq ▸ hσ.card_pos)
  obtain ⟨U, hU, -, h₂⟩ := h
  refine isIrreducible_of_forall_eq_smul_one fun A hA => ?_
  obtain ⟨c, hc⟩ := hσ.exists_eq_smul_one
    (mul_mem_intertwiners (conjTranspose_mem_intertwiners hU) (mul_mem_intertwiners hA hU))
  have := congrArg (U * · * Uᴴ) hc
  simp only [← Matrix.mul_assoc U Uᴴ, h₂, Matrix.one_mul, Matrix.mul_assoc A, Matrix.mul_one, Matrix.mul_smul,
    Matrix.smul_mul] at this
  exact ⟨c, this⟩

theorem multiplicity_eq_finrank_invariants (σ : UnitaryRep G m) (ρ : UnitaryRep G n) :
    multiplicity σ ρ = finrank ℂ (ρ.tensor σ.dual).invariants :=
  LinearEquiv.finrank_eq
    { toFun T := ⟨_, mem_invariants_tensor_dual.2 T.2⟩
      invFun v := ⟨of fun a b => v.1 (a, b), mem_invariants_tensor_dual.1 v.2⟩
      map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }

theorem multiplicity_eq_zero_iff : multiplicity σ ρ = 0 ↔ ∀ T ∈ intertwiners σ ρ, T = 0 := by
  rw [multiplicity_eq_finrank_invariants, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  exact ⟨fun h T hT => Matrix.ext fun a b => congrFun (h _ (mem_invariants_tensor_dual.2 hT)) (a, b),
    fun h v hv => funext fun p => congrFun₂ (h (of fun a b => v (a, b)) (mem_invariants_tensor_dual.1 hv)) p.1 p.2⟩

/-- An irreducible representation occurs in `ρ` exactly when it embeds in `ρ`. -/
theorem IsIrreducible.multiplicity_ne_zero_iff (hσ : σ.IsIrreducible) :
    multiplicity σ ρ ≠ 0 ↔ ∃ V ∈ intertwiners σ ρ, Vᴴ * V = 1 := by
  have := hσ.nonempty
  simp only [Ne, multiplicity_eq_zero_iff, not_forall]
  refine ⟨fun ⟨T, hT, h0⟩ => ?_, fun ⟨V, hV, h⟩ => ⟨V, hV, by rintro rfl; simp at h⟩⟩
  obtain ⟨c, hc⟩ := hσ.exists_smul_isometry hT h0
  exact ⟨_, Submodule.smul_mem _ c hT, hc⟩

theorem IsIrreducible.multiplicity_eq_zero (hσ : σ.IsIrreducible) (hρ : ρ.IsIrreducible) (h : ¬σ.Equivalent ρ) :
    multiplicity σ ρ = 0 := multiplicity_eq_zero_iff.2 fun _ => hσ.eq_zero_of_not_equivalent hρ h

end UnitaryRep
