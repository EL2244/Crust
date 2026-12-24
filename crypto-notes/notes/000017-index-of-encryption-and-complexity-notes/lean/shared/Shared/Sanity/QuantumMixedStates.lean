import Shared.Quantum.Entropy.Marginals
import Shared.Quantum.Entropy.DataProcessing
import Shared.Quantum.Mixed.Fidelity
import Shared.Sanity.QuantumCircuits

/-! # Tests of mixed states, channels and entropies

This file tests `IsDensity`, `IsEffect`, `IsPOVM`, `IsChannel`, `IsInstrument`, `marginal`, the entropies, `traceDist` and `fidelity`.
Each condition in the definitions excludes a known matrix or map, the Bell state has its textbook entropies in bits, and the
relative entropy has its usual value only under `SupportedOn`. -/

noncomputable section
namespace Shared.Quantum.Sanity.QuantumMixedStates
open Matrix Function QuantumCircuits
open scoped ComplexOrder

/-! ## Mixed states and channels -/

/-- Trace one is not enough for a state, and positivity is not enough either. -/
theorem not_isDensity : ¬IsDensity (diagonal fun b : Bool => if b then (2 : ℂ) else -1) ∧ ¬IsDensity (1 : Op Bool) :=
  ⟨fun h => absurd (Complex.nonneg_iff.1 (posSemidef_diagonal_iff.1 h.posSemidef false)).1 (by simp),
    fun h => by simpa using h.trace_eq_one⟩

/-- Twice the identity is not an effect. -/
theorem not_isEffect_two : ¬IsEffect (diagonal fun _ : Bool => (2 : ℂ)) := fun h => by
  have := h.expectation_le_one (isState_ket true).isDensity
  simp [expectation, trace, mul_apply, ketbra_apply, diagonal_apply, ket_apply] at this

/-- The transpose is positive and preserves the trace, but it is not a channel. -/
theorem not_isChannel_transpose : ¬IsChannel (transpose : Op Bool → Op Bool) := fun h => by
  let φ : Ket (Bool × Bool) := fun p => if p.1 = p.2 then 1 else 0
  let χ : Ket (Bool × Bool) := fun p => if p.1 = p.2 then 0 else if p.1 then 1 else -1
  have := expectation_nonneg (h.hasKraus.onLeft.posSemidef (posSemidef_ketbra φ)) (posSemidef_ketbra χ)
  simp [expectation, trace, mul_apply, Fintype.sum_prod_type, onLeft, ketbra_apply, φ, χ] at this
  linarith

/-- To keep one outcome of a measurement is completely positive, but it is not a channel. -/
theorem not_isChannel_postselect : ¬IsChannel fun ρ : Op Bool => proj (· = true) * ρ * (proj (· = true))ᴴ := fun h => by
  have := h.trace_eq 1
  simp [proj, trace] at this

/-- Two copies of the identity are not a measurement, and two copies of the identity map are not an instrument. -/
theorem not_isPOVM_not_isInstrument : ¬IsPOVM (fun _ : Bool => (1 : Op Bool)) ∧ ¬IsInstrument fun (_ : Bool) (ρ : Op Bool) => ρ :=
  ⟨fun h => by simpa using congrFun (congrFun h.sum_eq_one true) true, fun h => by
    have := h.sum_trace 1
    norm_num at this⟩

/-- The marginal of a product state is the product of the chosen factors. -/
theorem marginal_tensorPi {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] {ρ : ∀ a, Op (d a)}
    (h : ∀ a, (ρ a).trace = 1) (S : Finset α) : marginal (tensorPi ρ) S = tensorPi fun a : {a // a ∈ S} => ρ a := by
  ext x y
  have entry (z : ∀ a : {a // a ∉ S}, d a) :
      tensorPi ρ ((Equiv.piEquivPiSubtypeProd (· ∈ S) d).symm (x, z)) ((Equiv.piEquivPiSubtypeProd (· ∈ S) d).symm (y, z)) =
        (∏ a : {a // a ∈ S}, ρ a (x a) (y a)) * ∏ a : {a // a ∉ S}, ρ a (z a) (z a) := by
    rw [tensorPi_apply, ← Fintype.prod_subtype_mul_prod_subtype (· ∈ S)]
    refine congrArg₂ (· * ·) (Finset.prod_congr (by convert rfl) fun a _ => ?_) (Finset.prod_congr (by convert rfl) fun a _ => ?_) <;>
      simp [Equiv.piEquivPiSubtypeProd, a.2]
  refine (Finset.sum_congr rfl fun z _ => entry z).trans ?_
  rw [← Finset.mul_sum, ← Fintype.prod_sum fun (a : {a // a ∉ S}) i => ρ a i i, tensorPi_apply]
  simp [show ∀ a, ∑ i, ρ a i i = 1 from h]

/-! ## Entropies -/

/-- The entropy is that of the eigenvalues, by Mathlib's `Real.negMulLog`, in bits. -/
theorem vonNeumannEntropy_eq_negMulLog {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Op ι} (h : ρ.IsHermitian) :
    vonNeumannEntropy ρ = (∑ i, Real.negMulLog (h.eigenvalues i)) / Real.log 2 := by
  simp [vonNeumannEntropy_eq_sum_eigenvalues h, Real.negMulLog, Real.logb, Finset.sum_div, neg_div, mul_div_assoc]

/-- The Bell state (|00⟩ + |11⟩)/√2. -/
def bell : Ket (Bool × Bool) := fun p => if p.1 = p.2 then (((√2)⁻¹ : ℝ) : ℂ) else 0

/-- The square of the amplitude 1/√2. -/
private theorem half : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = ((2⁻¹ : ℝ) : ℂ) := invSqrtTwo_mul_self.trans (by simp)

/-- The Bell state has length one. -/
theorem isState_bell : IsState bell := by
  simp [IsState, normSq, bell, Fintype.sum_prod_type]
  norm_num

/-- Each half of the Bell state is maximally mixed. -/
theorem trace_bell : traceRight (ketbra bell bell) = (Fintype.card Bool : ℝ)⁻¹ • 1 ∧
    traceLeft (ketbra bell bell) = (Fintype.card Bool : ℝ)⁻¹ • 1 := by
  constructor <;> ext (_ | _) (_ | _) <;>
    simp only [traceRight_apply, traceLeft_apply, ketbra_apply, bell, Fintype.sum_bool] <;> simp [-Complex.ofReal_inv, half]

/-- The Bell state has entropy 0, conditional entropy −1 and mutual information 2, and its first half has entropy 1. -/
theorem entropies_bell : vonNeumannEntropy (ketbra bell bell) = 0 ∧ vonNeumannEntropy (traceRight (ketbra bell bell)) = 1 ∧
    conditionalEntropy (ketbra bell bell) = -1 ∧ mutualInformation (ketbra bell bell) = 2 := by
  have one : vonNeumannEntropy ((Fintype.card Bool : ℝ)⁻¹ • 1 : Op Bool) = 1 := by
    rw [vonNeumannEntropy_inv_card_smul_one]; simp
  simp only [conditionalEntropy, mutualInformation, trace_bell, one, isState_bell.vonNeumannEntropy_ketbra]
  norm_num

/-- The `marginal` of the Bell state on one qubit has entropy 1. -/
theorem entropy_marginal_bell (ψ : Ket (Fin 2 → Bool)) (hψ : ∀ y, ψ y = if y 0 = y 1 then (((√2)⁻¹ : ℝ) : ℂ) else 0) :
    vonNeumannEntropy (marginal (ketbra ψ ψ) {0}) = 1 := by
  let zero : {a : Fin 2 // a ∈ ({0} : Finset (Fin 2))} := ⟨0, by decide⟩
  let one : {a : Fin 2 // a ∉ ({0} : Finset (Fin 2))} := ⟨1, by decide⟩
  letI : Unique {a : Fin 2 // a ∈ ({0} : Finset (Fin 2))} := ⟨⟨zero⟩, by decide⟩
  letI : Unique {a : Fin 2 // a ∉ ({0} : Finset (Fin 2))} := ⟨⟨one⟩, by decide⟩
  have mixed : marginal (ketbra ψ ψ) {0} = (2 : ℝ)⁻¹ • 1 := by
    ext x y
    have same : x = y ↔ x zero = y zero := ⟨fun e => e ▸ rfl, fun e => funext fun a => by rwa [Subsingleton.elim a zero]⟩
    rw [marginal, traceRight_apply, ← (Equiv.funUnique _ Bool).symm.sum_comp, Fintype.sum_bool]
    cases hx : x zero <;> cases hy : y zero <;>
      simp [-Complex.ofReal_inv, ketbra_apply, hψ, Equiv.piEquivPiSubtypeProd, one_apply, same, zero, hx, hy, half]
  have general {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Op ι} (card : Fintype.card ι = 2) (h : ρ = (2 : ℝ)⁻¹ • 1) :
      vonNeumannEntropy ρ = 1 := by
    simpa [card, h] using vonNeumannEntropy_inv_card_smul_one (ι := ι)
  exact general (by simp) (by convert mixed)

/-- One qubit of the state that Hadamard and CNOT prepare has entropy 1. -/
theorem entropy_marginal_bell_circuit :
    let ψ := QCircuit.op [hadamardFirst, copyFirst] *ᵥ zeros
    vonNeumannEntropy (marginal (ketbra ψ ψ) {0}) = 1 :=
  entropy_marginal_bell _ bell_circuit

/-- The relative entropy of two orthogonal states is infinite, but the definition gives 0. It has its usual meaning only
under `SupportedOn`, which fails here. The trace distance is 1 and the fidelity is 0. -/
theorem relativeEntropy_orthogonal :
    let zero : Op Bool := diagonal fun b => ((if b then 0 else 1 : ℝ) : ℂ)
    let one : Op Bool := diagonal fun b => ((if b then 1 else 0 : ℝ) : ℂ)
    relativeEntropy zero one = 0 ∧ ¬SupportedOn zero one ∧ traceDist zero one = 1 ∧ fidelity zero one = 0 := by
  refine ⟨by simp only [relativeEntropy_diagonal]; simp, fun h => ?_, by simp only [traceDist_diagonal]; simp, ?_⟩
  · simpa [mulVec_diagonal] using congrFun (h (ket false) (by ext (_ | _) <;> simp [mulVec_diagonal, ket_apply])) false
  · rw [fidelity_diagonal (by rintro (_ | _) <;> simp) (by rintro (_ | _) <;> simp)]
    simp

/-- The relative entropy of |0⟩ to the maximally mixed qubit is one bit. -/
theorem relativeEntropy_pure_mixed : relativeEntropy (diagonal fun b : Bool => ((if b then 0 else 1 : ℝ) : ℂ))
    (diagonal fun _ => ((2⁻¹ : ℝ) : ℂ)) = 1 := by
  rw [relativeEntropy_diagonal]; simp

end Shared.Quantum.Sanity.QuantumMixedStates
