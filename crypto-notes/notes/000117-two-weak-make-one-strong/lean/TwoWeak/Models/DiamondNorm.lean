import TwoWeak.Circuits.Qubits
import TwoWeak.Definitions.Families
import Shared.Quantum.Mixed.Fidelity

/-!
# The error of a circuit in diamond norm

The paper measures the error of a circuit in diamond norm, and `ImplementsWithin` measures it on vectors. The two errors are
polynomially related. By Uhlmann's theorem, a circuit with a small error in diamond norm leaves its ancillas almost in a pure
state. That state hardly depends on the input, because any two inputs can be given in superposition.
-/

noncomputable section
namespace TwoWeak
open Matrix Shared.Quantum
open scoped Kronecker
variable {a b : ℕ} {R : Type} {δ : ℝ} {V : Op (Block (a + b))} {U : Op (Block a)}

/-- The state after `V` has run, with fresh ancillas, on an input that is entangled with a reference system `R`. -/
def runBeside (V : Op (Block (a + b))) (ψ : Ket (R × Block a)) : Ket ((R × Block a) × Block b) :=
  fun ((r, x), y) => (V *ᵥ (tensor (fun x => ψ (r, x)) zeros ∘ halves)) (Fin.append x y)

/-- Running `V` and discarding its ancillas is a channel within `2 δ` of `U` in diamond norm: on every input, however it is
entangled, their outputs are at trace distance at most `δ`. -/
def WithinDiamondDistance (δ : ℝ) (V : Op (Block (a + b))) (U : Op (Block a)) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (ψ : Ket (R × Block a)), IsState ψ →
    traceDist (traceRight (ketbra (runBeside V ψ) (runBeside V ψ))) (ketbra ((1 : Op R) ⊗ₖ U *ᵥ ψ) ((1 : Op R) ⊗ₖ U *ᵥ ψ)) ≤ δ

namespace Diamond

/-- The difference between the output of `V` on `ψ` and the intended output, with the ancillas in the state `χ`. -/
def error (V : Op (Block (a + b))) (U : Op (Block a)) (χ : Ket (Block b)) (ψ : Ket (Block a)) : Ket (Block (a + b)) :=
  V *ᵥ (tensor ψ zeros ∘ halves) - tensor (U *ᵥ ψ) χ ∘ halves

theorem error_smul (χ : Ket (Block b)) (c : ℂ) (ψ : Ket (Block a)) : error V U χ (c • ψ) = c • error V U χ ψ := by
  rw [error, error, mulVec_smul, tensor_smul_left, tensor_smul_left, smul_sub, ← mulVec_smul]
  rfl

theorem normSq_tensor_halves (ψ : Ket (Block a)) (χ : Ket (Block b)) : normSq (tensor ψ χ ∘ halves) = normSq ψ * normSq χ :=
  (normSq_comp_equiv _ halves).trans (normSq_tensor ψ χ)

variable [Fintype R]

theorem isState_runBeside (hV : IsUnitary V) {ψ : Ket (R × Block a)} (unit : IsState ψ) : IsState (runBeside V ψ) := by
  rw [IsState, ← unit.normSq_eq, normSq_eq_sum_fst ψ, ← normSq_comp_equiv _ (Equiv.prodAssoc ..).symm, normSq_eq_sum_fst]
  refine Finset.sum_congr rfl fun r _ => ?_
  change normSq ((V *ᵥ (tensor (fun x => ψ (r, x)) zeros ∘ halves)) ∘ halves.symm) = _
  rw [normSq_comp_equiv, hV.normSq_mulVec, normSq_tensor_halves, isState_zeros.normSq_eq, mul_one]

variable [DecidableEq R]

/-- Squared errors add up over the basis states of the reference system. -/
theorem normSq_runBeside_sub (χ : Ket (Block b)) (ψ : Ket (R × Block a)) :
    normSq (runBeside V ψ - tensor ((1 : Op R) ⊗ₖ U *ᵥ ψ) χ) = ∑ r, normSq (error V U χ fun x => ψ (r, x)) := by
  rw [← normSq_comp_equiv _ (Equiv.prodAssoc ..).symm, normSq_eq_sum_fst]
  refine Finset.sum_congr rfl fun r _ => Eq.trans (congrArg normSq (funext fun (x, y) => ?_))
    (normSq_comp_equiv _ halves.symm)
  have split : halves (Fin.append x y) = (x, y) := halves.apply_symm_apply (x, y)
  change _ - ((1 : Op R) ⊗ₖ U *ᵥ ψ) (r, x) * χ y = _ - tensor _ χ (halves (Fin.append x y))
  rw [one_kronecker_mulVec, split]
  rfl

/-- Any two inputs leave the ancillas close to one and the same state. -/
theorem exists_common_ancillas (h : WithinDiamondDistance δ V U) (hV : IsUnitary V) (hU : IsUnitary U)
    (ψ : Bool → Ket (Block a)) (unit : ∀ r, IsState (ψ r)) : ∃ χ, IsState χ ∧ ∀ r, ‖error V U χ (ψ r)‖₂ ≤ 2 * √δ := by
  obtain ⟨c, half⟩ : ∃ c : ℂ, ‖c‖ ^ 2 = 1 / 2 := ⟨uniformKet Bool true, by simpa using norm_uniformKet_sq true⟩
  let both : Ket (Bool × Block a) := fun p => (c • ψ p.1) p.2
  have input : IsState both := by
    rw [IsState, normSq_eq_sum_fst]
    change ∑ r, normSq (c • ψ r) = 1
    simp [normSq_smul, half, (unit _).normSq_eq]
  obtain ⟨W, isometry, close⟩ := exists_isometry_normSq_sub_le le_rfl (isState_runBeside hV input)
    (((IsIsometry.kronecker isUnitary_one hU).isState_mulVec input).tensor (isState_zeros (ι := Fin b)))
  rw [kronecker_mulVec_tensor, one_mulVec, ketbra_tensor, isState_zeros.isDensity.traceRight_kronecker,
    normSq_runBeside_sub] at close
  refine ⟨W *ᵥ zeros, isometry.isState_mulVec isState_zeros, fun r => ?_⟩
  have part : normSq (error V U (W *ᵥ zeros) (c • ψ r)) ≤ _ :=
    (Finset.single_le_sum (f := fun r => normSq (error V U (W *ᵥ zeros) (c • ψ r))) (fun _ _ => normSq_nonneg _)
      (Finset.mem_univ r)).trans close
  rw [error_smul, normSq_smul, half] at part
  calc ‖error V U (W *ᵥ zeros) (ψ r)‖₂ ≤ √(2 ^ 2 * δ) := norm₂_le_sqrt (by linarith [h Bool both input])
    _ = 2 * √δ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

end Diamond

open Diamond

theorem WithinDiamondDistance.implementsWithin (h : WithinDiamondDistance δ V U) (hV : IsUnitary V) (hU : IsUnitary U) :
    ImplementsWithin (6 * √δ) V U := by
  obtain ⟨χ, state, onZeros⟩ := exists_common_ancillas h hV hU (fun _ => zeros) fun _ => isState_zeros
  refine ⟨χ, state, fun ψ unit => show ‖error V U χ ψ‖₂ ≤ _ from ?_⟩
  obtain ⟨χ', -, onBoth⟩ := exists_common_ancillas h hV hU (cond · ψ zeros) (Bool.rec isState_zeros unit)
  have moved {φ : Ket (Block a)} (unit : IsState φ) : ‖error V U χ φ - error V U χ' φ‖₂ = ‖χ' - χ‖₂ := by
    rw [show error V U χ φ - error V U χ' φ = tensor (U *ᵥ φ) (χ' - χ) ∘ halves from funext fun z => by simp [error, mul_sub],
      norm₂_eq_sqrt, normSq_tensor_halves, (hU.isState_mulVec unit).normSq_eq, one_mul, norm₂_eq_sqrt]
  have first : ‖error V U χ' zeros‖₂ ≤ 2 * √δ := onBoth false
  have second : ‖error V U χ' ψ‖₂ ≤ 2 * √δ := onBoth true
  linarith [onZeros true, moved unit, moved isState_zeros, norm₂_sub_le (error V U χ zeros) (error V U χ' zeros),
    (abs_le.1 (abs_norm₂_sub_le (error V U χ ψ) (error V U χ' ψ))).2]

theorem ImplementsWithin.withinDiamondDistance (h : ImplementsWithin δ V U) (hV : IsUnitary V) (hU : IsUnitary U) :
    WithinDiamondDistance δ V U := by
  obtain ⟨χ, state, close : ∀ ψ, IsState ψ → ‖error V U χ ψ‖₂ ≤ δ⟩ := h
  have nonneg : 0 ≤ δ := (norm₂_nonneg _).trans (close zeros isState_zeros)
  have scaled (ψ : Ket (Block a)) : normSq (error V U χ ψ) ≤ δ ^ 2 * normSq ψ := by
    obtain ⟨φ, unit, multiple⟩ := exists_eq_smul_state ψ
    rw [multiple, error_smul, normSq_smul, normSq_smul, unit.normSq_eq, mul_one, mul_comm, ← norm₂_sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm₂_nonneg _) (close φ unit) 2) (sq_nonneg _)
  intro R _ _ ψ unit
  rw [← state.isDensity.traceRight_kronecker (ketbra ((1 : Op R) ⊗ₖ U *ᵥ ψ) _), ← ketbra_tensor]
  refine (isChannel_traceRight.traceDist_le _ _).trans <| (traceDist_ketbra_le (isState_runBeside hV unit)
    (((IsIsometry.kronecker isUnitary_one hU).isState_mulVec unit).tensor state)).trans (le_of_sq_le_sq ?_ nonneg)
  rw [norm₂_sq, normSq_runBeside_sub]
  refine (Finset.sum_le_sum fun r _ => scaled _).trans_eq ?_
  rw [← Finset.mul_sum, ← normSq_eq_sum_fst, unit.normSq_eq, mul_one]

end TwoWeak
