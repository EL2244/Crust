import TwoWeak.Circuits.Approximation
import Shared.Probability.Basic
import Shared.Quantum.Circuits.Parallel

/-!
# The outcome of a circuit

A unitary is applied to |0…0⟩ and every qubit is measured. Circuits on separate qubits have independent outcomes, and a circuit
that is selected by qubits in uniform superposition behaves as if it had been selected by coin tosses.
-/

noncomputable section
namespace TwoWeak.Uniform
open Function Matrix Shared.Quantum
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {U : Op (ι → Bool)} {V : Op (κ → Bool)}

open Classical in
/-- The law of the result when `U |0…0⟩` is measured. It is used only for unitary `U`. -/
def outcome (U : Op (ι → Bool)) : Law (ι → Bool) := if h : IsUnitary U then (h.isState_mulVec isState_zeros).law else unif _

theorem pr_outcome (hU : IsUnitary U) (E : (ι → Bool) → Prop) : (outcome U).pr E = outcomeProb (U *ᵥ zeros) E := by
  rw [outcome, dite_eq_left hU, IsState.pr_law]

theorem mass_outcome (hU : IsUnitary U) (z : ι → Bool) : (outcome U).mass z = ‖(U *ᵥ zeros) z‖ ^ 2 :=
  (pr_outcome hU _).trans (outcomeProb_single _ z)

theorem outcome_basisMap {f : (ι → Bool) → ι → Bool} (unitary : IsUnitary (basisMap f)) :
    outcome (basisMap f) = .pure (f fun _ => false) := Law.ext_pr fun z => by
  rw [pr_outcome unitary, zeros, basisMap_mulVec_ket, outcomeProb_ket, Law.pr_eq]
  rfl

/-- Idle qubits do not matter. -/
theorem outcome_onWires (hU : IsUnitary U) (w : ι ↪ κ) : (outcome (onWires w U)).map (· ∘ w) = outcome U := by
  have start : zeros = embedKet w (fun _ => false) zeros := funext fun y => by
    have split := eq_overwrite_iff w ((fun _ => false) ∘ w) y fun _ => false
    simp only [overwrite_self] at split
    simp only [zeros, ket_def, embedKet, split, ite_and]
    congr
  refine Law.ext_pr fun z => ?_
  rw [Law.pr_map, pr_outcome (hU.onWires w), pr_outcome hU, start, onWires_mulVec_embedKet]
  exact outcomeProb_embedKet w _ _ (· = z)

/-- A circuit with a small error has nearly the right outcome. -/
theorem close_outcome {δ : ℝ} {W : Op (ι ⊕ κ → Bool)} (close : Approximates δ W U) (hW : IsUnitary W) (hU : IsUnitary U) :
    Close δ ((outcome W).map (· ∘ Sum.inl)) (outcome U) := fun E => by
  rw [Law.pr_map, pr_outcome hW, pr_outcome hU, ← sideBySide_zeros]
  exact close.abs_outcomeProb_sub_le hW hU isState_zeros E

/-! ## Independent runs -/

/-- Two operators on separate qubits. -/
def beside (U : Op (ι → Bool)) (V : Op (κ → Bool)) : Op (ι ⊕ κ → Bool) := onWires .inl U * onWires .inr V

theorem isUnitary_beside (hU : IsUnitary U) (hV : IsUnitary V) : IsUnitary (beside U V) := (hU.onWires _).mul (hV.onWires _)

theorem beside_mul (U U' : Op (ι → Bool)) (V V' : Op (κ → Bool)) : beside U V * beside U' V' = beside (U * U') (V * V') := by
  simp only [beside, onWires_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (onWires _ V), onWires_comm Embedding.inr V Embedding.inl U' fun _ _ => Sum.inr_ne_inl, Matrix.mul_assoc]

/-- Measuring the qubits `ι` first. -/
theorem outcome_of_amplitudes {W : Op (ι ⊕ κ → Bool)} {V : (ι → Bool) → Op (κ → Bool)} (hW : IsUnitary W) (hU : IsUnitary U)
    (hV : ∀ x, IsUnitary (V x)) (amplitudes : ∀ x y, (W *ᵥ zeros) (Sum.elim x y) = (U *ᵥ zeros) x * (V x *ᵥ zeros) y) :
    outcome W = (outcome U).bind fun x => (outcome (V x)).map (Sum.elim x) := Law.ext' fun f => by
  simp only [Law.ex_bind, Law.ex_map, outcome, dite_eq_left hW, dite_eq_left hU, dite_eq_left (hV _), IsState.ex_law]
  simp only [sum_sumElim, amplitudes, norm_mul, mul_pow, Finset.mul_sum, mul_assoc]

theorem outcome_beside (hU : IsUnitary U) (hV : IsUnitary V) :
    outcome (beside U V) = (outcome U).bind fun x => (outcome V).map (Sum.elim x) :=
  outcome_of_amplitudes (isUnitary_beside hU hV) hU (fun _ => hV) fun x y => by
    rw [beside, ← mulVec_mulVec, ← sideBySide_zeros, onWires_inr_sideBySide, onWires_inl_sideBySide]
    rfl

theorem outcome_blockwise {U : κ → Op (ι → Bool)} (unitary : IsUnitary (blockwise U)) (each : ∀ k, IsUnitary (U k)) :
    outcome (blockwise U) = (Law.pi fun k => outcome (U k)).map uncurry := Law.ext_mass fun z => by
  have start : (zeros : Ket (κ × ι → Bool)) = fun x => ∏ k, zeros (curry x k) := funext fun x => by
    simp [zeros, ket_def, Finset.prod_boole, funext_iff]
  refine Eq.trans ?_ (Law.mass_map_of_injective _ uncurry_injective (curry z)).symm
  rw [mass_outcome unitary, start, blockwise_mulVec_prod U fun _ => zeros]
  simp only [Law.mass_pi, mass_outcome (each _), norm_prod, Finset.prod_pow]

/-! ## Coins -/

theorem outcome_hadamardTransform : outcome (hadamardTransform ι) = unif _ := Law.ext_pr fun z => by
  rw [pr_outcome isUnitary_hadamardTransform, hadamardTransform_mulVec_zeros, outcomeProb_uniformKet, pr_unif]

/-- Deferred measurement: the qubits that select a circuit might as well be measured first. -/
theorem outcome_selectedBy {V : (ι → Bool) → Op (κ → Bool)} (hU : IsUnitary U) (hV : ∀ x, IsUnitary (V x)) :
    outcome (selectedBy V * onWires .inl U) = (outcome U).bind fun x => (outcome (V x)).map (Sum.elim x) :=
  outcome_of_amplitudes ((isUnitary_selectedBy hV).mul (hU.onWires _)) hU hV fun x y => by
    rw [← mulVec_mulVec, ← sideBySide_zeros, onWires_inl_sideBySide, selectedBy_mulVec]
    exact congrFun (mulVec_smul (V x) ((U *ᵥ zeros) x) zeros) y

end TwoWeak.Uniform
