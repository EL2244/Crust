import QuantumOracleQueries.Background.Approximating.Errors
import Shared.LinearAlgebra.OperatorNormBounds

/-!
# Blocks of a unitary, and oblivious amplification

The block of a circuit is what it does to its qubits when its ancillas start in `|0⟩` and are found in `|0⟩` at the end. This
need not be unitary. If it is nearly a unitary, then the ancillas nearly always return, and the circuit nearly applies that
unitary. If it is a small multiple `sin θ` of a unitary, then three runs of the circuit raise the factor to `sin 3θ`, whatever
the state of the qubits is. This is the oblivious amplitude amplification of Berry, Childs, Cleve, Kothari and Somma.
-/

noncomputable section
namespace QuantumOracleQueries.BlockEncoding
open Matrix Shared.Quantum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (ι κ) in
/-- The isometry that adds ancillas in the state `|0⟩`. -/
def addAncillas : Matrix (ι ⊕ κ → Bool) (ι → Bool) ℂ := of fun z x => sideBySide (ket x) zeros z

omit [DecidableEq κ] in
theorem addAncillas_mulVec (ψ : Ket (ι → Bool)) : addAncillas ι κ *ᵥ ψ = sideBySide ψ zeros := by
  ext z
  simp [addAncillas, mulVec, dotProduct, sideBySide, ket_apply, mul_comm]

theorem isIsometry_addAncillas : IsIsometry (addAncillas ι κ) :=
  isIsometry_of_normSq fun ψ => by rw [addAncillas_mulVec, normSq_sideBySide, isState_zeros.normSq_eq, mul_one]

/-- The part of `V` in which the ancillas start and end in `|0⟩`. -/
def block (V : Op (ι ⊕ κ → Bool)) : Op (ι → Bool) := (addAncillas ι κ)ᴴ * V * addAncillas ι κ

theorem braket_block (V : Op (ι ⊕ κ → Bool)) (φ ψ : Ket (ι → Bool)) :
    braket φ (block V *ᵥ ψ) = braket (sideBySide φ zeros) (V *ᵥ sideBySide ψ zeros) := by
  simp only [← addAncillas_mulVec, braket_mulVec_left, block, mulVec_mulVec, Matrix.mul_assoc]

/-- **A circuit whose block is nearly a unitary nearly applies that unitary.** -/
theorem implementsWithin_of_block {V : Op (ι ⊕ κ → Bool)} {U : Op (ι → Bool)} (hV : IsUnitary V) (hU : IsUnitary U) {δ : ℝ}
    (hδ : 0 ≤ δ) (near : ∑ y, ∑ x, ‖U y x - block V y x‖ ≤ δ ^ 2 / 2) : ImplementsWithin δ V U := fun ψ => by
  have entry_le (y x : ι → Bool) : ‖U y x - block V y x‖ ≤ ∑ x, ‖U y x - block V y x‖ :=
    Finset.single_le_sum (f := fun x => ‖U y x - block V y x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ x)
  have small : (U - block V).opNorm ≤ δ ^ 2 / 2 := opNorm_le_of_row_col_sums (by positivity)
    (fun y => near.trans' (Finset.single_le_sum (f := fun y => ∑ x, ‖U y x - block V y x‖)
      (fun y _ => (norm_nonneg _).trans (entry_le y y)) (Finset.mem_univ y)))
    fun x => near.trans' (Finset.sum_le_sum fun y _ => entry_le y x)
  suffices normSq (sideBySide (U *ᵥ ψ) zeros - V *ᵥ sideBySide ψ zeros) ≤ δ ^ 2 * normSq ψ by
    rw [norm₂_sub_comm]
    simpa only [Real.sqrt_sq hδ] using norm₂_le_sqrt_mul this
  calc _ = 2 * (braket (U *ᵥ ψ) ((U - block V) *ᵥ ψ)).re := by
        rw [normSq_sub, sub_mulVec, braket_sub_right, Complex.sub_re, braket_block, ← normSq_eq_re]
        simp only [hV.normSq_mulVec, hU.normSq_mulVec, normSq_sideBySide, isState_zeros.normSq_eq]
        ring
    _ ≤ 2 * (‖U *ᵥ ψ‖₂ * (δ ^ 2 / 2 * ‖ψ‖₂)) := mul_le_mul_of_nonneg_left ((re_braket_le _ _).trans
        (mul_le_mul_of_nonneg_left (l2Norm_mulVec_le_of_opNorm_le small ψ) (norm₂_nonneg _))) zero_le_two
    _ = δ ^ 2 * normSq ψ := by rw [hU.norm₂_mulVec, ← norm₂_sq]; ring

/-! ## Amplification -/

variable (ι κ) in
/-- The reflection that changes the sign when the ancillas are in `|0⟩`. -/
def markClean : Op (ι ⊕ κ → Bool) := diagonal fun z => if ∀ k, z (.inr k) = false then -1 else 1

omit [DecidableEq κ] in
theorem markClean_eq : markClean ι κ = 1 - (2 : ℂ) • (addAncillas ι κ * (addAncillas ι κ)ᴴ) := by
  ext z z'
  have same : z = z' ↔ z ∘ Sum.inl = z' ∘ Sum.inl ∧ z ∘ Sum.inr = z' ∘ Sum.inr := by simp [funext_iff]
  have clean : (∀ k, z (.inr k) = false) ↔ z ∘ Sum.inr = fun _ => false := by simp [funext_iff]
  have product : (addAncillas ι κ * (addAncillas ι κ)ᴴ) z z' =
      if z ∘ Sum.inl = z' ∘ Sum.inl then zeros (z ∘ Sum.inr) * zeros (z' ∘ Sum.inr) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (z' ∘ Sum.inl) (fun x _ h => by simp [addAncillas, sideBySide, ket_of_ne h.symm])
      (by simp)]
    simp [addAncillas, sideBySide, zeros, ket_apply (z' ∘ Sum.inl)]
  simp only [markClean, diagonal_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, product, same, clean,
    zeros, ket_apply]
  grind

/-- One round of amplification runs the circuit forwards, backwards and forwards again, with reflections in between. -/
def amplified (V : Op (ι ⊕ κ → Bool)) : Op (ι ⊕ κ → Bool) := -(V * markClean ι κ * Vᴴ * markClean ι κ * V)

/-- **Amplification applies the triple-angle formula to the block.** -/
theorem block_amplified {V : Op (ι ⊕ κ → Bool)} (hV : IsUnitary V) :
    block (amplified V) = (3 : ℂ) • block V - (4 : ℂ) • (block V * (block V)ᴴ * block V) := by
  have hJ := (isIsometry_addAncillas (ι := ι) (κ := κ)).conjTranspose_mul
  simp only [block, amplified, markClean_eq]
  generalize addAncillas ι κ = J at hJ
  have undo (M : Matrix (ι ⊕ κ → Bool) (ι → Bool) ℂ) : Vᴴ * (V * M) = M := by
    rw [← Matrix.mul_assoc, hV.conjTranspose_mul, Matrix.one_mul]
  have redo (M : Matrix (ι ⊕ κ → Bool) (ι → Bool) ℂ) : V * (Vᴴ * M) = M := by
    rw [← Matrix.mul_assoc, hV.mul_conjTranspose, Matrix.one_mul]
  have remove (M : Op (ι → Bool)) : Jᴴ * (J * M) = M := by rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.mul_assoc, conjTranspose_mul, conjTranspose_conjTranspose, undo, redo, remove, hJ]
  ext y x
  simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end QuantumOracleQueries.BlockEncoding
