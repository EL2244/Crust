import NoQuantumKEM.Background.Weights

/-!
# An algorithm as a unitary circuit

Suppose that `n` queries to `H` apply the isometry `A H`. Then `A H` can be carried out by adding ancillas and running a
unitary circuit with `n` queries. Such a circuit can be run backwards, and the hybrid argument applies to it.

Below, the isometries `input` and `output` say where in the circuit's register the input and the output lie.
-/

namespace NoQuantumKEM
open Matrix Shared.Quantum
open scoped Kronecker

variable {X Y : Register} [AddCommGroup Y] {W R : Type} [Fintype W] [DecidableEq W] [Fintype R]
  {A : (X → Y) → Matrix R W ℂ} {n : ℕ}

theorem isometry_cancel_left {T : Type} {E : Matrix R W ℂ} (h : IsIsometry E) (B : Matrix W T ℂ) :
    Eᴴ * (E * B) = B := by
  rw [← Matrix.mul_assoc, h.conjTranspose_mul, Matrix.one_mul]

variable [DecidableEq R]

/-- The circuit alternates between queries and the unitaries `step`. -/
theorem exists_steps (h : QueryImplements standardOracle A n) :
    ∃ (Work : Register) (step : ℕ → Op ((X × Y) × Work)) (input : Matrix ((X × Y) × Work) W ℂ)
      (output : Matrix ((X × Y) × Work) R ℂ), (∀ s, IsUnitary (step s)) ∧ IsIsometry input ∧ IsIsometry output ∧
      ∀ H, evolve (fun s => step s * standardOracle H ⊗ₖ (1 : Op Work)) n * input = output * A H := by
  obtain ⟨size, run⟩ := QuerySteps.exists_run (h ((X → Y) × W) Prod.fst fun j => ket j.2)
  obtain ⟨query⟩ : Nonempty (X × Y) := inferInstance
  obtain ⟨Work, input, output, hinput, houtput, large⟩ : ∃ (Work : Register) (input : Matrix ((X × Y) × Work) W ℂ)
      (output : Matrix ((X × Y) × Work) R ℂ), IsIsometry input ∧ IsIsometry output ∧ size ≤ Fintype.card Work :=
    have large : size ≤ Fintype.card (Fin (size + 1) ⊕ W ⊕ R) := by rw [Fintype.card_sum, Fintype.card_fin]; omega
    have : Nonempty (Fin (size + 1) ⊕ W ⊕ R) := ⟨.inl 0⟩
    have place : (fun z : W ⊕ R => (query, (.inr z : Fin (size + 1) ⊕ W ⊕ R))).Injective :=
      fun _ _ same => Sum.inr_injective (congrArg Prod.snd same)
    ⟨⟨Fin (size + 1) ⊕ W ⊕ R⟩, _, _, isIsometry_basisMap (place.comp Sum.inl_injective),
      isIsometry_basisMap (place.comp Sum.inr_injective), large⟩
  obtain ⟨first, step, hfirst, hstep, result⟩ :=
    run Work large (fun j => input *ᵥ ket j.2) (fun j => output *ᵥ A j.1 *ᵥ ket j.2)
      (funext fun _ => funext fun _ => hinput.braket_mulVec _ _)
      (funext fun _ => funext fun _ => houtput.braket_mulVec _ _)
  exact ⟨Work, step, _, _, hstep, hfirst.mul hinput, houtput, fun H => ext_ket fun w => by
    simpa only [← mulVec_mulVec] using result (H, w)⟩

/-- The whole circuit is the unitary `U H`. -/
theorem exists_unitary_circuit (h : QueryImplements standardOracle A n) :
    ∃ (T : Register) (U : (X → Y) → Op T) (input : Matrix T W ℂ) (output : Matrix T R ℂ),
      QueryImplements standardOracle U n ∧ IsIsometry input ∧ IsIsometry output ∧ ∀ H, U H * input = output * A H := by
  obtain ⟨Work, step, input, output, hstep, hinput, houtput, run⟩ := exists_steps h
  have circuit := QueryImplements.evolve (U := fun (H : X → Y) s => step s * standardOracle H ⊗ₖ (1 : Op Work))
    (fun s => ((QueryImplements.oracle _).kronecker_one Work).const_mul (hstep s)) n
  exact ⟨⟨(X × Y) × Work⟩, _, input, output, circuit.cast (by simp), hinput, houtput, run⟩

/-- The hybrid argument for the run on the input `ψ`. -/
theorem exists_weights_on_input (h : QueryImplements standardOracle A n) {ψ : Ket W} (hψ : IsState ψ) :
    ∃ w, AreQueryWeights n w ∧ ∀ G G', ‖A G *ᵥ ψ - A G' *ᵥ ψ‖₂ ≤ hybridBound n w G G' := by
  obtain ⟨Work, step, input, output, hstep, hinput, houtput, run⟩ := exists_steps h
  obtain ⟨w, weights, close⟩ :=
    exists_weights (n := n) ⟨Work, n, input *ᵥ ψ, hinput.isState_mulVec hψ, step, hstep, fun _ => ()⟩ le_rfl
  refine ⟨w, weights, fun G G' => ?_⟩
  rw [← houtput.norm₂_mulVec, mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← run, ← run, ← mulVec_mulVec, ← mulVec_mulVec]
  exact close G G'

end NoQuantumKEM
