import Shared.Quantum.Programs.Model
import Shared.Quantum.Programs.Padding
import Shared.LinearAlgebra.OperatorNormBounds

/-! # A circuit realizes an isometry

The input is placed on some of the qubits, with zeros on the others. After the circuit the output is on some of the qubits, and
the others are zero again. A finite set of gates can only approximate a rotation, so we allow an error of 2⁻²¹⁰⁰ for each gate.
Errors then add just as costs do, and need never be mentioned again until the circuit is finished. -/

noncomputable section
namespace Shared.Quantum
open Matrix Function Complexity
open scoped Kronecker
variable {α β γ K K' ι κ : Type} [Register α] [Register β] [Register γ] [Register K] [Register K']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {c c' : ℝ}

/-- The error that is allowed for each gate. -/
@[irreducible] def precision : ℝ := (1 / 2) ^ 2100

theorem precision_pos : 0 < precision := by rw [precision]; exact pow_pos one_half_pos _

/-- The distance between `U` and `V`, when the input is on the qubits `u` and the output on the qubits `v`. -/
def defect (U : Op (ι → Bool)) (u : Idx α ↪ ι) (v : Idx β ↪ ι) (V : Matrix β α ℂ) : ℝ :=
  (U * place u - place v * V).opNorm

/-- Idle qubits make no difference. -/
theorem defect_onWires (w : ι ↪ κ) (U : Op (ι → Bool)) (u : Idx α ↪ ι) (v : Idx β ↪ ι) (V : Matrix β α ℂ) :
    defect (onWires w U) (u.trans w) (v.trans w) V = defect U u v V := by
  rw [defect, place_trans, place_trans, ← Matrix.mul_assoc, onWires_mul_pad, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_sub, opNorm_isometry_mul (isIsometry_basisMap (pad_injective w)), defect]

theorem defect_mul {U U' : Op (ι → Bool)} (u : Idx α ↪ ι) (v : Idx β ↪ ι) (w : Idx γ ↪ ι) {V : Matrix β α ℂ}
    {W : Matrix γ β ℂ} (hU : IsUnitary U') (hV : IsIsometry V) :
    defect (U' * U) u w (W * V) ≤ defect U u v V + defect U' v w W := by
  refine (opNorm_sub_le_add_sub _ (U' * (place v * V)) _).trans (add_le_add ?_ ?_)
  · rw [Matrix.mul_assoc, ← Matrix.mul_sub, opNorm_isometry_mul hU, defect]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul]
    exact opNorm_mul_le_left _ (opNorm_le_one_iff.2 fun ψ => (hV.norm₂_mulVec ψ).le)

variable [Model]

/-- One circuit of cost at most `c` applies the isometry `V H` when the oracle is `H`, and restores its ancillas. -/
structure Realizes (c : ℝ) (V : Oracle → Matrix β α ℂ) : Prop where
  isIsometry : ∀ H, IsIsometry (V H)
  circuit : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (U : Oracle → Op (ι → Bool)) (u : Idx α ↪ ι) (v : Idx β ↪ ι),
    Exactly c U ∧ ∀ H, defect (U H) u v (V H) ≤ c * precision

theorem Exactly.realizes_of_eq {U : Oracle → Op (ι → Bool)} {V : Oracle → Matrix β α ℂ} (h : Exactly c U)
    (hV : ∀ H, IsIsometry (V H)) (u : Idx α ↪ ι) (v : Idx β ↪ ι) (e : ∀ H, U H * place u = place v * V H) : Realizes c V :=
  ⟨hV, ι, _, _, U, u, v, h, fun H => by rw [defect, e, sub_self, opNorm_zero]; exact mul_nonneg h.nonneg precision_pos.le⟩

theorem Exactly.realizes {U : Oracle → Op (ι → Bool)} (h : Exactly c U) : Realizes c U := by
  have : place (α := ι → Bool) (positions ι).toEmbedding = 1 :=
    (congrArg basisMap (funext pad_positions)).trans basisMap_id
  exact h.realizes_of_eq h.isUnitary (positions ι).toEmbedding (positions ι).toEmbedding fun H => by
    rw [this, Matrix.mul_one, Matrix.one_mul]

theorem realizes_one : Realizes 0 fun _ => (1 : Op α) :=
  letI := Classical.decEq (Idx α)
  Exactly.one.realizes_of_eq (fun _ => isUnitary_one) (.refl _) (.refl _) (by simp)

namespace Realizes
variable {V : Oracle → Matrix β α ℂ} {W : Oracle → Matrix γ β ℂ}

theorem nonneg : Realizes c V → 0 ≤ c | ⟨_, _, _, _, _, _, _, h, _⟩ => h.nonneg

theorem congr {V' : Oracle → Matrix β α ℂ} (h : Realizes c V) (e : ∀ H, V H = V' H) : Realizes c V' := funext e ▸ h

theorem mono : Realizes c V → c ≤ c' → Realizes c' V
  | ⟨hV, ι, _, _, U, u, v, h, e⟩, hc =>
    ⟨hV, ι, _, _, U, u, v, h.mono hc, fun H => (e H).trans (mul_le_mul_of_nonneg_right hc precision_pos.le)⟩

/-- The input of the second circuit is joined to the output of the first. -/
theorem andThen : Realizes c V → Realizes c' W → Realizes (c + c') fun H => W H * V H
  | ⟨hV, ι, _, _, U, u, v, h, e⟩, ⟨hW, κ, _, _, U', v', w, h', e'⟩ => by
    obtain ⟨g, hg⟩ := exists_glue v v'
    refine ⟨fun H => (hW H).mul (hV H), ι ⊕ κ, _, _, _, u.trans .inl, w.trans g, (h.embed .inl).andThen (h'.embed g), fun H => ?_⟩
    refine (defect_mul _ (v'.trans g) _ ((h'.embed g).isUnitary H) (hV H)).trans ?_
    rw [defect_onWires, hg, defect_onWires, add_mul]
    exact add_le_add (e H) (e' H)

theorem frame (γ : Type) [Register γ] : Realizes c V → Realizes c fun H => V H ⊗ₖ (1 : Op γ)
  | ⟨hV, ι, _, _, U, u, v, h, e⟩ => by
    let := Classical.decEq (Idx γ)
    refine ⟨fun H => (hV H).kronecker isUnitary_one, ι ⊕ Idx γ, _, _, _, u.sumMap (.refl _), v.sumMap (.refl _), h.embed .inl,
      fun H => le_trans ?_ (e H)⟩
    let σ := Equiv.sumArrowEquivProdArrow ι (Idx γ) Bool
    let E : Matrix (Idx γ → Bool) γ ℂ := basisMap qubits
    have placed {α : Type} [Register α] (u : Idx α ↪ ι) :
        place (α := α × γ) (ι := ι ⊕ Idx γ) (u.sumMap (.refl _)) = (place u ⊗ₖ E).submatrix σ (Equiv.refl _) := by
      ext z ⟨a, g⟩
      have : pad (κ := Idx (α × γ)) (u.sumMap (.refl _)) (qubits (a, g)) = Sum.elim (pad u (qubits a)) (qubits g) :=
        (congrArg _ (qubits_pair a g)).trans (pad_sumMap ..)
      refine ((ket_apply _ z).symm.trans (congrArg (ket · z) this)).trans ?_
      rw [← sideBySide_ket]
      exact congrArg₂ (· * ·) (ket_apply _ _) (ket_apply _ _)
    have wires : onWires .inl (U H) = (U H ⊗ₖ (1 : Op (Idx γ → Bool))).submatrix σ σ := Matrix.ext (onWires_inl_apply _)
    calc _ = (((U H * place u - place v * V H) ⊗ₖ E).submatrix σ (Equiv.refl _)).opNorm := by
          rw [defect, placed, placed, wires, submatrix_mul_equiv]
          change (_ - (place v ⊗ₖ E * V H ⊗ₖ (1 : Op γ)).submatrix σ (Equiv.refl _)).opNorm = _
          rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
          exact congrArg _ (Matrix.ext fun _ _ => (sub_mul _ _ _).symm)
      _ ≤ _ := by
          rw [opNorm_submatrix_equiv, opNorm_kronecker]
          exact mul_le_of_le_one_right (opNorm_nonneg _)
            (opNorm_le_one_iff.2 fun ψ => ((isIsometry_basisMap qubits_injective).norm₂_mulVec ψ).le)

/-- Qubits that start as zeros and end as zeros are ancillas. A further error is paid for by further gates. -/
theorem restrict {W : Oracle → Matrix K' K ℂ} {p : α → K} {p' : β → K'} (h : Realizes c W) (hp : IsPadding p)
    (hp' : IsPadding p') (hV : ∀ H, IsIsometry (V H)) (hc : 0 ≤ c')
    (close : ∀ H, (W H * basisMap p - basisMap p' * V H).opNorm ≤ c' * precision) : Realizes (c + c') V := by
  obtain ⟨ι, _, _, U, u, v, h, e⟩ := h.circuit
  obtain ⟨u', hu⟩ := hp.place u
  obtain ⟨v', hv⟩ := hp'.place v
  refine ⟨hV, ι, _, _, U, u', v', h.mono (by linarith), fun H => ?_⟩
  rw [defect, hu, hv, add_mul]
  refine (opNorm_sub_le_add_sub _ (place v * (W H * basisMap p)) _).trans (add_le_add ?_ ?_)
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul]
    refine (opNorm_mul_le_left _ ?_).trans (e H)
    rw [← opNorm_isometry_mul (isIsometry_place u), ← hu]
    exact opNorm_le_one_iff.2 fun ψ => ((isIsometry_place u').norm₂_mulVec ψ).le
  · rw [Matrix.mul_assoc, ← Matrix.mul_sub, opNorm_isometry_mul (isIsometry_place v)]
    exact close H

theorem restrict_of_eq {W : Oracle → Matrix K' K ℂ} {p : α → K} {p' : β → K'} (h : Realizes c W) (hp : IsPadding p)
    (hp' : IsPadding p') (e : ∀ H, W H * basisMap p = basisMap p' * V H) : Realizes c V := by
  have iso {α K : Type} [Register α] [Register K] {p : α → K} : IsPadding p → IsIsometry (basisMap p) :=
    fun ⟨w, hw⟩ => isIsometry_basisMap fun a b e => qubits_injective (pad_injective w (by rw [hw, hw, e]))
  refine (h.restrict hp hp' (fun H => isIsometry_of_normSq fun ψ => ?_) le_rfl (by simp [e, opNorm_zero])).mono (add_zero c).le
  rw [← (iso hp').normSq_mulVec, mulVec_mulVec, ← e, ((h.isIsometry H).mul (iso hp)).normSq_mulVec]

theorem rewire (h : Realizes c V) {e : K' ≃ β} {f : K ≃ α} (he : IsWiring e) (hf : IsWiring f) :
    Realizes c fun H => (V H).submatrix e f :=
  h.restrict_of_eq hf.isPadding he.isPadding fun H => by
    ext b a
    obtain ⟨b, rfl⟩ := e.surjective b
    simp [mul_apply, basisMap_apply]

/-- A unitary is inverted by running its circuit backwards. -/
theorem inverse (h : Realizes c V) (hV : ∀ H, V H * (V H)ᴴ = 1) : Realizes c fun H => (V H)ᴴ := by
  obtain ⟨ι, _, _, U, u, v, hU, e⟩ := h.circuit
  refine ⟨fun H => by simpa [IsIsometry] using hV H, ι, _, _, _, v, u, hU.inverse, fun H => le_trans (le_of_eq ?_) (e H)⟩
  rw [defect, defect, opNorm_sub_comm, ← opNorm_isometry_mul (hU.isUnitary H), ← opNorm_mul_coisometry _ (hV H),
    Matrix.mul_sub, ← Matrix.mul_assoc (U H) (U H)ᴴ, IsIsometry.mul_conjTranspose (hU.isUnitary H)]
  simp only [Matrix.sub_mul, Matrix.mul_assoc, (h.isIsometry H).conjTranspose_mul, Matrix.mul_one, Matrix.one_mul]

/-- Qubits that no gate touches can be dropped. -/
theorem few_qubits (h : Realizes c V) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (U : Oracle → Op (ι → Bool))
    (u : Idx α ↪ ι) (v : Idx β ↪ ι), Fintype.card ι ≤ 4 * c + len α + len β ∧
    Exactly c U ∧ ∀ H, defect (U H) u v (V H) ≤ c * precision := by
  obtain ⟨ι, _, _, U, u, v, hU, e⟩ := h.circuit
  obtain ⟨S, hS, small⟩ := hU.support
  let T := S ∪ Finset.univ.map u ∪ Finset.univ.map v
  have card : T.card ≤ S.card + len α + len β := (Finset.card_union_le _ _).trans <|
    add_le_add ((Finset.card_union_le _ _).trans (by simp [card_idx])) (by simp [card_idx])
  obtain ⟨w, hw⟩ : ∃ w : Fin T.card ↪ ι, ∀ i ∈ T, i ∈ Set.range w :=
    ⟨T.equivFin.symm.toEmbedding.trans (.subtype _), fun i hi =>
      ⟨T.equivFin ⟨i, hi⟩, congrArg Subtype.val (T.equivFin.symm_apply_apply _)⟩⟩
  obtain ⟨W, hW, eW⟩ := small _ w fun i hi => hw i (by simp [T, hi])
  obtain ⟨u', hu⟩ := exists_trans_eq u w fun j => hw _ (by simp [T])
  obtain ⟨v', hv⟩ := exists_trans_eq v w fun j => hw _ (by simp [T])
  refine ⟨_, _, _, W, u', v', ?_, hW, fun H => ?_⟩
  · have : (T.card : ℝ) ≤ S.card + len α + len β := by exact_mod_cast card
    rw [Fintype.card_fin]; linarith
  · rw [← defect_onWires w, hu, hv, ← eW]; exact e H

end Realizes
end Shared.Quantum
