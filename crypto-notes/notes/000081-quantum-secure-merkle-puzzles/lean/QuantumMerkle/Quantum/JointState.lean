import QuantumMerkle.Quantum.Means
import Shared.Probability.Fourier.Binary

/-!
# An algorithm beside the hidden value

The hidden value `ω` is held in superposition beside the algorithm, and we follow the expectation of an operator on `ω`. The
algorithm's own unitaries do not change it. In the Hadamard basis of the answer register, a query only changes signs. So it is
enough to know what these signs do to the operator.
-/

noncomputable section
namespace QuantumMerkle
open Matrix Complexity Cryptography Shared.Quantum
open scoped Kronecker
variable {Ω X R Out : Type} [Fintype Ω] [Fintype R] {b : ℕ}

/-! ## The Hadamard basis of the answer register -/

def walshHadamard (b : ℕ) : Op (Str b) := of fun y y' => ((√(2 ^ b))⁻¹ * bitSign (y ⬝ᵥ y') : ℝ)

theorem isUnitary_walshHadamard : IsUnitary (walshHadamard b) := by
  have orthogonal (y y' : Str b) : ∑ x : Str b, (√(2 ^ b))⁻¹ * bitSign (x ⬝ᵥ y) * ((√(2 ^ b))⁻¹ * bitSign (x ⬝ᵥ y')) =
      if y = y' then (1 : ℝ) else 0 :=
    calc _ = (√(2 ^ b) * √(2 ^ b))⁻¹ * ∑ x : Str b, bitSign ((y - y') ⬝ᵥ x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [sub_dotProduct, bitSign_sub, dotProduct_comm y, dotProduct_comm y', mul_inv]
          ring
      _ = _ := by rw [Real.mul_self_sqrt (by positivity), Cube.sum_bitSign_dotProduct]; simp [sub_eq_zero]
  ext y y'
  simp only [Matrix.mul_apply, conjTranspose_apply, walshHadamard, of_apply, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, orthogonal, Matrix.one_apply]
  split <;> simp

/-- In the Hadamard basis a query only changes signs. -/
theorem walshHadamard_mulVec_shift (ψ : Ket (Str b)) (c y : Str b) :
    (walshHadamard b *ᵥ fun y' => ψ (y' - c)) y = bitSign (y ⬝ᵥ c) * (walshHadamard b *ᵥ ψ) y := by
  rw [mulVec, mulVec, dotProduct, dotProduct.eq_def (fun j => walshHadamard b y j), Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.addRight c)]
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, walshHadamard, of_apply, dotProduct_add, bitSign_add]
  push_cast
  ring

/-! ## Expectations in a joint state -/

/-- The expectation of `W` in the joint state `∑ |ω⟩ ⊗ Ψ ω`. -/
def jointMean (W : Op Ω) (Ψ : Ω → Ket R) : ℝ := ∑ r, meanIn (Ψ · r) W

/-- It depends only on the inner products of the vectors `Ψ ω`, which a unitary preserves. -/
theorem jointMean_unitary [DecidableEq R] (W : Op Ω) (Ψ : Ω → Ket R) {U : Op R} (unitary : IsUnitary U) :
    jointMean W (fun ω => U *ᵥ Ψ ω) = jointMean W Ψ := by
  have gram (Ψ : Ω → Ket R) : ∑ r, braket (Ψ · r) (W *ᵥ (Ψ · r)) = ∑ ω, ∑ ω', W ω ω' * braket (Ψ ω) (Ψ ω') := by
    simp only [braket_def, mulVec, dotProduct, Finset.mul_sum, mul_left_comm (W _ _)]
    exact Finset.sum_comm_cycle.symm
  simp only [jointMean, meanIn, ← Complex.re_sum, gram, unitary.braket_mulVec]

variable [Fintype X] [DecidableEq X] (μ : Law Ω) (H : Ω → X → Str b) (A : QueryAlgorithm (X × Str b) Out)

/-- The joint state after `t` queries to `H ω`, when `ω` starts in the state `|μ⟩`. -/
def jointState (t : ℕ) (ω : Ω) : Ket ((X × Str b) × A.Work) := lawKet μ ω • A.state (standardOracle (H ω)) t

theorem sum_normSq_jointState (t : ℕ) : ∑ r, normSq (jointState μ H A t · r) = 1 := by
  refine Finset.sum_comm.trans (.trans (Fintype.sum_congr _ _ fun ω => ?_) (isState_lawKet μ))
  exact (normSq_smul _ _).trans (by rw [(A.state_isState (isUnitary_standardOracle _) t).normSq_eq, mul_one])

theorem jointMean_start (W : Op Ω) : jointMean W (jointState μ H A 0) = meanIn (lawKet μ) W := by
  have column (r) : (jointState μ H A 0 · r) = A.start r • lawKet μ := funext fun ω => by simp [jointState, mul_comm]
  simp only [jointMean, column, meanIn_smul, ← Finset.sum_mul]
  rw [← normSq, A.start_isState.normSq_eq, one_mul]

/-- A query raises an expectation by no more than its signs do. -/
theorem jointMean_succ_le [DecidableEq Ω] {W : Op Ω} {κ η : ℝ}
    (query : ∀ x y v, meanIn (signs (y ⬝ᵥ H · x) *ᵥ v) W ≤ κ * meanIn v W + η * normSq v) (t : ℕ) :
    jointMean W (jointState μ H A (t + 1)) ≤ κ * jointMean W (jointState μ H A t) + η := by
  have unitary : IsUnitary (((1 : Op X) ⊗ₖ walshHadamard b) ⊗ₖ (1 : Op A.Work)) :=
    (isUnitary_one.kronecker isUnitary_walshHadamard).kronecker isUnitary_one
  set Ψ := jointState μ H A t
  calc _ = jointMean W fun ω => standardOracle (H ω) ⊗ₖ (1 : Op A.Work) *ᵥ Ψ ω := by
        rw [← jointMean_unitary W (fun ω => _ *ᵥ Ψ ω) (A.step_isUnitary t)]
        exact congrArg _ (funext fun ω => by simp only [Ψ, jointState, A.state_succ, mulVec_smul])
    _ ≤ κ * jointMean W Ψ + η * jointMean 1 Ψ := by
        rw [← jointMean_unitary W _ unitary, ← jointMean_unitary W Ψ unitary, ← jointMean_unitary 1 Ψ unitary]
        simp only [jointMean, Finset.mul_sum, ← Finset.sum_add_distrib, meanIn_one]
        refine Finset.sum_le_sum fun ⟨⟨x, y⟩, r⟩ _ => (congrArg (meanIn · W) (funext fun ω => ?_)).trans_le (query x y _)
        simp only [signs, mulVec_diagonal, kronecker_one_mulVec, one_kronecker_mulVec, standardOracle_mulVec]
        exact walshHadamard_mulVec_shift (fun y' => Ψ ω ((x, y'), r)) _ _
    _ = _ := by simp only [jointMean.eq_1 1, meanIn_one, Ψ, sum_normSq_jointState, mul_one]

end QuantumMerkle
