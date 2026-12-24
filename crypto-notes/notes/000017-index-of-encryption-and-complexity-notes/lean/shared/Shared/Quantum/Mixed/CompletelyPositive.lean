import Shared.Quantum.Mixed.Dilation

/-! # Channels as completely positive maps of C⋆-algebras

The operators on a register form a C⋆-algebra. The channels are exactly Mathlib's completely positive maps between two such
algebras that preserve the trace. -/

noncomputable section
namespace Shared.Quantum
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
variable {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype R] {Φ : Op ι → Op κ}

/-- A matrix of operators on one register is an operator on two registers. -/
def ofBlocks : CStarMatrix R R (Op ι) ≃⋆+* Op (R × ι) where
  __ := CStarMatrix.ofMatrixRingEquiv.symm.trans (compRingEquiv R ι ℂ)
  map_star' _ := rfl

theorem posSemidef_ofBlocks {M : CStarMatrix R R (Op ι)} : (ofBlocks M).PosSemidef ↔ 0 ≤ M := by
  rw [← nonneg_iff_posSemidef, ← map_le_map_iff (ofBlocks (R := R) (ι := ι)) (a := 0), map_zero]

theorem hasKraus_iff_completelyPositiveMap : HasKraus Φ ↔ ∃ Ψ : Op ι →CP Op κ, ⇑Ψ = Φ := by
  constructor
  · intro h
    refine ⟨⟨{ toFun := Φ, map_add' := h.map_add, map_smul' := h.map_smul }, fun k M hM => ?_⟩, rfl⟩
    exact posSemidef_ofBlocks.1 (h.onRight.posSemidef (posSemidef_ofBlocks.2 hM))
  · rintro ⟨Ψ, rfl⟩
    have pos {ρ : Op (ι × ι)} (h : ρ.PosSemidef) : (onRight Ψ ρ).PosSemidef :=
      posSemidef_ofBlocks.2 (Ψ.map_cstarMatrix_nonneg (ofBlocks.symm ρ) (posSemidef_ofBlocks.1 h))
    exact ⟨_, _, exists_kraus_of_choi Ψ.toLinearMap
      ((pos ((posSemidef_ketbra (entangledKet ι)).submatrix Prod.swap)).submatrix Prod.swap)⟩

theorem isChannel_iff_completelyPositiveMap :
    IsChannel Φ ↔ (∃ Ψ : Op ι →CP Op κ, ⇑Ψ = Φ) ∧ ∀ ρ, (Φ ρ).trace = ρ.trace := by
  rw [isChannel_iff, hasKraus_iff_completelyPositiveMap]

end Shared.Quantum
