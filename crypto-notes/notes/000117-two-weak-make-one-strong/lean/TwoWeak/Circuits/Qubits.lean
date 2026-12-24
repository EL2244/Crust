import TwoWeak.Definitions.Circuits
import Shared.LinearAlgebra.VectorNorm
import Shared.Quantum.Circuits.Control
import Shared.Quantum.Circuits.Measuring

/-! # Numbered and named qubits

The access models number their qubits. Circuits are easier to build on qubits with names in a sum of types. -/

noncomputable section
namespace TwoWeak
open Matrix Shared.Quantum
variable {a b : ℕ}

theorem onQubits_mul (U V : Op (Block a × Block b)) : onQubits (U * V) = onQubits U * onQubits V :=
  (submatrix_mul_equiv U V halves halves halves).symm

theorem onQubits_one : onQubits (1 : Op (Block a × Block b)) = 1 := submatrix_one_equiv halves

theorem isUnitary_onQubits {U : Op (Block a × Block b)} (h : IsUnitary U) : IsUnitary (onQubits U) :=
  (onQubits_mul Uᴴ U).symm.trans ((congrArg onQubits h.conjTranspose_mul).trans onQubits_one)

theorem onQubits_controlled (U : Block a → Op (Block b)) :
    onQubits (controlled U) = onWires finSumFinEquiv.toEmbedding (selectedBy U) := by
  ext y x
  rw [onWires_equiv_apply]
  rfl

theorem onQubits_standardOracle (f : Block a → Block b) :
    onQubits (standardOracle f) = onWires finSumFinEquiv.toEmbedding (xorOracle f) := by
  ext y x
  rw [onWires_equiv_apply]
  exact if_congr ⟨fun h => funext (Sum.rec (congrFun (congrArg Prod.fst h)) (congrFun (congrArg Prod.snd h))),
    fun h => Prod.ext (funext fun i => congrFun h (.inl i)) (funext fun i => congrFun h (.inr i))⟩ rfl rfl

theorem onWires_symm_onWires {ι κ : Type} (e : ι ≃ κ) (U : Op (ι → Bool)) :
    onWires e.symm.toEmbedding (onWires e.toEmbedding U) = U := by
  ext y x
  simp [onWires_equiv_apply, Function.comp_def]

/-- Every vector is a multiple of a state. -/
theorem exists_eq_smul_state {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (ψ : Ket ι) :
    ∃ φ, IsState φ ∧ ψ = (‖ψ‖₂ : ℂ) • φ := by
  obtain rfl | nonzero := eq_or_ne ψ 0
  · exact ⟨ket (Classical.arbitrary ι), isState_ket _, by simp⟩
  · exact ⟨_, isState_iff_norm₂.2 (l2Norm_normalize nonzero), by simp [smul_smul, (l2Norm_pos.2 nonzero).ne']⟩

/-- A verdict on the outcome of a measurement may be written to a fresh qubit, which is measured instead. -/
theorem outcomeProb_xorOracle {ι : Type} [Fintype ι] [DecidableEq ι] (verdict : (ι → Bool) → Unit → Bool) (ψ : Ket (ι → Bool)) :
    outcomeProb (xorOracle verdict *ᵥ sideBySide ψ zeros) (· (.inr ()) = true) = outcomeProb ψ (verdict · () = true) := by
  have written : xorOracle verdict *ᵥ sideBySide ψ zeros = fun z => ψ (z ∘ .inl) * ket (verdict (z ∘ .inl)) (z ∘ .inr) := by
    funext z
    rw [xorOracle, basisMap_mulVec_of_involutive fun z => by ext (_ | _) <;> simp [Function.comp_def]]
    exact congrArg _ (ket_apply_congr (by simp [funext_iff]))
  rw [written, outcomeProb_dependent ψ fun x => ket (verdict x), outcomeProb_eq]
  simp [outcomeProb_ket]

end TwoWeak
