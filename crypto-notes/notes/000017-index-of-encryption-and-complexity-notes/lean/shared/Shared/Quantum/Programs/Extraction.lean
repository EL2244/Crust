import Shared.Quantum.Programs.Runs

/-! # The way out: from `Runs` to a circuit with classical input and output -/

noncomputable section
namespace Shared.Quantum
open Matrix Function Complexity
variable {α β In Out : Type} [Register α] [Register β] [Fintype In] [DecidableEq In] {c : ℝ}

theorem mul_precision_le {n : ℕ} (hc : c ≤ 2 ^ n) (hn : n ≤ 2000) : c * precision ≤ 1 / 2 ^ 100 := by
  have small : precision ≤ (1 / 2) ^ (n + 100) := by
    rw [precision]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc _ ≤ (2 : ℝ) ^ n * (1 / 2) ^ (n + 100) := mul_le_mul hc small precision_pos.le (by positivity)
    _ = _ := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

/-- The circuit behind `Runs c V`, with its input bits named by `input` and the bits `output` of its result measured. -/
theorem Runs.exists_algorithm [Model] {V : Oracle → Matrix β α ℂ} (h : Runs c V) (input : In ≃ Idx α) (output : Out ↪ Idx β) :
    ∃ A : OracleCircuitAlgorithm Model.gates Model.Query In Out, Model.cost A.circuit ≤ c ∧ ∀ (H : Oracle) a E,
      |A.prob (fun _ => xorOracle H) (qubits a ∘ input) E - outcomeProb (V H *ᵥ ket a) fun b => E (qubits b ∘ output)| ≤
        c * precision := by
  obtain ⟨ι, _, _, U, u, v, hU, close⟩ := h.realizes.circuit
  obtain ⟨g, hg⟩ : ∃ g : ι ↪ In ⊕ Fin (Fintype.card ι), ∀ i, g (u (input i)) = .inl i :=
    have ⟨g, hg⟩ := exists_glue (.refl In) (input.toEmbedding.trans u)
    ⟨g.trans (.sumMap (.refl In) (Fintype.equivFin ι).toEmbedding), fun i =>
      congrArg (Sum.map id (Fintype.equivFin ι)) (DFunLike.congr_fun hg i)⟩
  obtain ⟨C, cost, op⟩ := hU.embed g
  refine ⟨⟨_, C, output.trans (v.trans g)⟩, cost, fun H a E => ?_⟩
  have start : inputState (qubits a ∘ input) zeros = place (u.trans g) *ᵥ ket a := by
    rw [place, basisMap_mulVec_ket]
    refine (sideBySide_ket _ _).trans (congrArg ket (pad_eq (fun j => ?_) ?_).symm)
    · obtain ⟨i, rfl⟩ := input.surjective j
      exact congrArg (Sum.elim (qubits a ∘ input) _) (hg i)
    · rintro (i | i) hi
      exacts [(hi ⟨input i, hg i⟩).elim, rfl]
  have finish (ψ : Ket β) : (outcomeProb ψ fun b => E (qubits b ∘ output)) =
      outcomeProb (place (v.trans g) *ᵥ ψ) fun z => E (z ∘ output.trans (v.trans g)) := by
    rw [outcomeProb_eq_normSq, outcomeProb_eq_normSq, ← (isIsometry_place (v.trans g)).normSq_mulVec, mulVec_mulVec,
      mulVec_mulVec]
    congr 2
    ext z b
    have : pad (v.trans g) (qubits b) ∘ output.trans (v.trans g) = qubits b ∘ output := funext fun _ => pad_apply (v.trans g) ..
    simp only [proj, mul_diagonal, diagonal_mul, place, basisMap_apply]
    by_cases hz : z = pad (v.trans g) (qubits b)
    · subst hz
      by_cases hE : E (qubits b ∘ output) <;> simp only [this, hE, ite_true, ite_false, mul_one, one_mul]
    · rw [ite_eq_right hz, mul_zero, zero_mul]
  simp only [OracleCircuitAlgorithm.prob, OracleCircuitAlgorithm.probWithAdvice]
  rw [op, start, finish]
  refine (abs_outcomeProb_sub_le
    (IsIsometry.isState_mulVec ((hU.embed g).isUnitary H) ((isIsometry_place _).isState_mulVec (isState_ket a)))
    ((isIsometry_place _).isState_mulVec ((h.isIsometry H).isState_mulVec (isState_ket a))) _).trans ?_
  rw [mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, mulVec_ket]
  exact (l2Norm_col_le_opNorm _ a).trans ((defect_onWires ..).trans_le (close H))

end Shared.Quantum
