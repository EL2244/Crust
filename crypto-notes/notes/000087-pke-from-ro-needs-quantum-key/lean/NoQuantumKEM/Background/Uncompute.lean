import NoQuantumKEM.Background.Unitaries
import Shared.LinearAlgebra.Projections

/-!
# Run, copy, uncompute

An algorithm that measures its input can give the input back: run it, copy the outcome, and run it backwards. If the
outcome has the POVM element `E`, then the part of the state in which the ancillas come out clean is `E ρ E`. So a state
whose outcome is nearly certain is hardly disturbed. Lemma 7.5 and Remark 10.1 of the paper both use this.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Shared.Quantum
open scoped ComplexOrder

variable {X Y W : Register} [AddCommGroup Y] {R α : Type} [Fintype R] [DecidableEq R] {A : (X → Y) → Matrix R W ℂ}
  {n : ℕ}

/-- The channel `M` outputs an outcome and a state. What it leaves of `ρ` with the outcome `a` is `E ρ E`, and perhaps
more. -/
def LeavesAtLeast (M : Op W → Op (α × W)) (a : α) (E : Op W) : Prop :=
  ∀ ρ : Op W, ρ.PosSemidef → (branch (M ρ) a - E * ρ * E).PosSemidef

/-- A channel takes away the ancillas that the isometry `E` added. If they are not clean, it outputs a fixed state. -/
theorem exists_ancilla_removal {E : Matrix R W ℂ} (hE : IsIsometry E) :
    ∃ Ψ : Op R → Op W, IsChannel Ψ ∧ ∀ σ : Op R, σ.PosSemidef → (Ψ σ - Eᴴ * σ * E).PosSemidef := by
  have dirty := (isProjection_mul_conjTranspose hE).one_sub
  obtain ⟨reset, hreset⟩ : ∃ Ψ : Op R → Op W, IsChannel Ψ :=
    ⟨_, isChannel_traceLeft.comp isDensity_maximallyMixed.isChannel_kronecker⟩
  have junk := hreset.hasKraus.comp (hasKraus_conj (1 - E * Eᴴ))
  refine ⟨_, isChannel_iff.2 ⟨(hasKraus_conj Eᴴ).add junk, fun σ => ?_⟩, fun σ hσ => ?_⟩
  · rw [trace_add, hreset.trace_eq, trace_mul_cycle Eᴴ, trace_mul_cycle (1 - E * Eᴴ), dirty.conjTranspose_mul_self,
      conjTranspose_conjTranspose, ← trace_add, ← add_mul, add_sub_cancel, one_mul]
  · simpa only [conjTranspose_conjTranspose, add_sub_cancel_left] using junk.posSemidef hσ

variable [Nonempty R]

/-- An algorithm can be run backwards, on any state. -/
theorem exists_backward_run (h : QueryImplements standardOracle A n) :
    ∃ Ψ : (X → Y) → Op R → Op W, Costs Ψ n ∧ ∀ H (σ : Op R), σ.PosSemidef → (Ψ H σ - (A H)ᴴ * σ * A H).PosSemidef := by
  obtain ⟨T, U, input, output, forwards, hinput, houtput, run⟩ := exists_unitary_circuit h
  obtain ⟨remove, channel, clean⟩ := exists_ancilla_removal hinput
  have backwards : Costs (fun H (σ : Op R) => (U H)ᴴ * output * σ * ((U H)ᴴ * output)ᴴ) n :=
    ((forwards.inverse (H := fun H => H)).mul_const houtput).hasQueryChannel
  refine ⟨_, backwards.map channel, fun H σ hσ => ?_⟩
  have whole : A H = outputᴴ * (U H * input) := by rw [run, isometry_cancel_left houtput]
  simpa only [whole, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using
    clean _ ((backwards.isChannel H).hasKraus.posSemidef hσ)

/-- Run the algorithm, measure a function of its output, and run it backwards. -/
theorem run_copy_uncompute [Fintype α] [DecidableEq α] [Nonempty α] (h : QueryImplements standardOracle A n)
    (outcome : R → α) :
    ∃ M : (X → Y) → Op W → Op (α × W), Costs M (2 * n) ∧
      ∀ H a, LeavesAtLeast (M H) a ((A H)ᴴ * proj (outcome · = a) * A H) := by
  obtain ⟨Ψ, backwards, undoes⟩ := exists_backward_run h
  have forwards : Costs (fun H (ρ : Op W) => A H * ρ * (A H)ᴴ) n := h.hasQueryChannel
  have measure : IsInstrument fun a (σ : Op R) => proj (outcome · = a) * σ * (proj (outcome · = a))ᴴ :=
    isInstrument_kraus <| by
      simpa only [(isProjection_proj _).conjTranspose_mul_self] using (isPOVM_proj outcome).sum_eq_one
  refine ⟨_, ((forwards.map measure.isChannel_controlled).andThen (backwards.onRight α)).mono (two_mul n).ge,
    fun H a ρ hρ => ?_⟩
  simpa only [branch_onRight, branch_controlled, conjTranspose_proj, Matrix.mul_assoc] using
    undoes H _ ((measure.hasKraus a).posSemidef ((hasKraus_conj (A H)).posSemidef hρ))

end NoQuantumKEM
