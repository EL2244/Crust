import Superlinear.Quantum.LocalOperators
import Superlinear.Quantum.Registers
import Shared.LinearAlgebra.SingularValues
import Shared.Probability.Fourier.Cube

/-! # The bias as an expectation, and removing the advice (Lemma 20.2, Steps 1 and 2)

The bias of a quantum circuit on the input `x` is the expectation, in the advice state, of an observable `H x`: write
`x` down, run the circuit, read the sign of the output, and undo it all. A correlation of the bias is then at most the
norm of a weighted sum of these observables. That norm shows in a diagonal entry of a high power, and there the advice
no longer appears. -/

noncomputable section
namespace Superlinear.Quantum
open Complexity Shared.Quantum Matrix Function

variable {α : Type} [Bits α] {ι : Type} [Fintype ι] [DecidableEq ι] {k s : ℕ}

theorem isLocalProduct_circuit (C : QCircuit (gatesOn k) ι) : IsLocalProduct k (fun _ : α => C.op) C.length := by
  induction C with
  | nil => exact .one
  | cons g C ih =>
    have first : IsLocal k fun _ : α => g.op :=
      ⟨Fin g.gate.arity, inferInstance, inferInstance, g.wires, fun _ => 0, fun _ => g.gate.matrix,
        (Fintype.card_fin _).trans_le g.mem.1, .const 0, fun _ => opNorm_le_one_of_isometry g.mem.2, fun _ => rfl⟩
    rw [List.length_cons, Nat.add_comm]
    exact ih.mul first.product

/-- One local operator for each `i ∈ S` writes bit `i` of the input on a register of zeros. -/
theorem exists_writing [DecidableEq (Idx α)] (hk : 1 ≤ k) (S : Finset (Idx α)) :
    ∃ T : α → Op (Idx α → Bool), IsLocalProduct k T S.card ∧
      ∀ x, T x *ᵥ zeros = ket fun i => decide (i ∈ S) && bitsOf x i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_, .one, fun x => by simp [zeros, -mulVec_ket]⟩
  | insert i S hi ih =>
    obtain ⟨T, product, writes⟩ := ih
    let flip (b : F2) (v : Fin 1 → Bool) : Fin 1 → Bool := update v 0 (xor (v 0) (b = 1))
    have reversible (b : F2) : Involutive (flip b) := fun v => by simp [flip]
    have first : IsLocal k fun x : α => onWires (wire₁ i) (basisMap (flip (bit i x))) :=
      ⟨Fin 1, inferInstance, inferInstance, wire₁ i, bit i, fun b => basisMap (flip b), hk, IsProj.id.bit i,
        fun b => opNorm_le_one_of_isometry (isIsometry_basisMap (reversible b).injective), fun _ => rfl⟩
    refine ⟨_, Finset.card_insert_of_notMem hi ▸ product.step first, fun x => ?_⟩
    rw [← mulVec_mulVec, writes, onWires_basisMap, basisMap_mulVec_ket]
    refine congrArg ket ((overwrite_update (wire₁ i) _ 0 _).trans (funext fun j => ?_))
    by_cases h : j = i <;> simp [h, hi, bitsOf]

/-- **Step 1.** The bias is the expectation of an observable that is a product of few local operators. The zeros on
which the input is written count as advice. -/
theorem exists_observable (hk : 1 ≤ k) {f : α → Law F2} (h : HasQuantumCirc k f s) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (advice : Ket (ι → Bool)) (H : α → Op (ι → Bool)) (m : ℕ),
      IsState advice ∧ m ≤ 2 * (len α + s) + 1 ∧ IsLocalProduct k H m ∧ (∀ x, (H x).IsHermitian) ∧
      ∀ x, (((f x).ex bitSign : ℝ) : ℂ) = braket advice (H x *ᵥ advice) := by
  classical
  obtain ⟨a, advice, C, output, isState, size, outcome⟩ := h
  obtain ⟨T, writing, writes⟩ := exists_writing (α := α) hk Finset.univ
  rw [Finset.card_univ, card_idx] at writing
  let V (x : α) := C.op * onWires Embedding.inl (T x)
  let Z : Op (Idx α ⊕ Fin a → Bool) := diagonal fun z => (bitSign (z (output ())) : ℝ)
  have run : IsLocalProduct k V (len α + C.length) := (isLocalProduct_circuit C).mul (writing.embed _)
  have read : IsLocal k fun _ : α => Z :=
    ⟨Fin 1, inferInstance, inferInstance, wire₁ (output ()), fun _ => 0, fun _ => diagonal fun v => (bitSign (v 0) : ℝ),
      hk, .const 0, fun _ => opNorm_le_one_of_isometry (isUnitary_diagonal fun v => by simp),
      fun _ => (onWires_diagonal (wire₁ (output ())) fun v => (bitSign (v 0) : ℝ)).symm⟩
  have hermitian : Z.IsHermitian := isHermitian_diagonal_iff.2 fun z => Complex.conj_ofReal _
  refine ⟨Idx α ⊕ Fin a, inferInstance, inferInstance, sideBySide zeros advice, fun x => (V x)ᴴ * Z * V x, _,
    (isState_ket _).sideBySide isState, ?_, (run.adjoint.mul read.product).mul run,
    fun x => isHermitian_conjTranspose_mul_mul _ hermitian, fun x => ?_⟩
  · omega
  have final : V x *ᵥ sideBySide zeros advice = C.op *ᵥ inputState (bitsOf x) advice := by
    rw [← mulVec_mulVec, onWires_inl_sideBySide, writes]
    simp only [Finset.mem_univ, decide_true, Bool.true_and]
    rfl
  have bias : (f x).ex bitSign = born (C.op *ᵥ inputState (bitsOf x) advice) fun z => bitSign (z (output ())) :=
    measures_iff.2 (outcome x) fun b => bitSign (b ())
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← braket_mulVec_left, final, bias, born, braket_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mulVec_diagonal, mul_left_comm, Complex.star_def, Complex.conj_mul']
  push_cast
  ring

/-- Only the qubits that are used matter. Every correlation of the bias is at most the norm of an operator on these. -/
theorem exists_small_observable (hk : 1 ≤ k) {f : α → Law F2} (h : HasQuantumCirc k f s) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (H : α → Op (ι → Bool)) (m : ℕ),
      m ≤ 2 * (len α + s) + 1 ∧ Fintype.card ι ≤ k * m ∧ IsLocalProduct k H m ∧ (∀ x, (H x).IsHermitian) ∧
      ∀ (Ω : Type) [Fintype Ω] (X : Ω → α) (φ : Ω → ℝ),
        |∑ ω, φ ω * (f (X ω)).ex bitSign| ≤ (∑ ω, (φ ω : ℂ) • H (X ω)).opNorm := by
  obtain ⟨ι, _, _, advice, H, m, isState, few, product, hermitian, bias⟩ := exists_observable hk h
  obtain ⟨used, small, restrict⟩ := product.exists_used
  obtain ⟨H', product', same⟩ := restrict used fun _ hi => hi
  refine ⟨used, inferInstance, inferInstance, H', m, few, by rwa [Fintype.card_coe], product',
    fun x => ?_, fun Ω _ X φ => ?_⟩
  · refine onWires_injective (Embedding.subtype (· ∈ used)) ?_
    rw [← conjTranspose_onWires, ← same]
    exact hermitian x
  · have expectation : ((∑ ω, φ ω * (f (X ω)).ex bitSign : ℝ) : ℂ) =
        braket advice (onWires (Embedding.subtype (· ∈ used)) (∑ ω, (φ ω : ℂ) • H' (X ω)) *ᵥ advice) := by
      simp only [onWires_sum, onWires_smul, ← same, sum_mulVec, smul_mulVec, braket_sum_right, braket_smul_right,
        ← bias, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, expectation]
    refine (norm_star_dotProduct_mulVec_le advice _ advice).trans ?_
    rw [isState.norm₂_eq, mul_one, mul_one]
    exact opNorm_onWires_le _ _

/-- **Step 2.** The norm of a Hermitian matrix shows in some diagonal entry of a high power. The loss is the dimension,
however high the power is. -/
theorem exists_large_diagonal {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {H : Op n} (hH : H.IsHermitian)
    (j : ℕ) : ∃ y, H.opNorm ^ 2 ^ (j + 1) ≤ Fintype.card n * ((H ^ 2 ^ (j + 1)) y y).re := by
  obtain ⟨y, largest⟩ := Finite.exists_max fun y => ((H ^ 2 ^ (j + 1)) y y).re
  refine ⟨y, ?_⟩
  calc H.opNorm ^ 2 ^ (j + 1) ≤ (H ^ 2 ^ (j + 1)).trace.re := by
        rw [pow_succ' 2]
        exact hH.opNorm_pow_le_re_trace (by positivity)
    _ ≤ _ := by simpa [Matrix.trace] using Finset.univ.sum_le_card_nsmul _ _ fun z _ => largest z

/-- A power of a weighted sum of matrices, multiplied out. -/
theorem sum_smul_pow {n Ω : Type} [Fintype n] [DecidableEq n] [Fintype Ω] (φ : Ω → ℂ) (H : Ω → Op n) (q : ℕ) :
    (∑ ω, φ ω • H ω) ^ q = ∑ ω : Fin q → Ω, (∏ i, φ (ω i)) • (List.ofFn fun i => H (ω i)).prod := by
  let product := MultilinearMap.mkPiAlgebraFin ℂ q (Op n)
  calc _ = product fun _ => ∑ ω, φ ω • H ω := (MultilinearMap.mkPiAlgebraFin_apply_const _).symm
    _ = ∑ ω : Fin q → Ω, product fun i => φ (ω i) • H (ω i) := product.map_sum fun _ ω => φ ω • H ω
    _ = _ := Finset.sum_congr rfl fun ω _ => product.map_smul_univ _ _

end Superlinear.Quantum
