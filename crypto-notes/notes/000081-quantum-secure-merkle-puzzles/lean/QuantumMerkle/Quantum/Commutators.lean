import QuantumMerkle.Quantum.AdversaryMatrix
import Shared.Quantum.Mixed.Density
import Shared.LinearAlgebra.OperatorNormBounds

/-! # Commutators with diagonal matrices

A query acts on the tables as a diagonal matrix, and moves the expectation of an operator by at most the norm of their
commutator. This file has the two ways in which the paper bounds such a commutator. -/

noncomputable section
namespace QuantumMerkle
open Matrix Complexity Cryptography Shared.Quantum
open scoped Kronecker
variable {Ω Ω' Y : Type} {A : Op Ω} {u : Ω → ℂ}

theorem isHermitian_kronecker {B : Op Ω'} (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  rw [IsHermitian, conjTranspose_kronecker, hA.eq, hB.eq]

variable [Fintype Ω] [DecidableEq Ω] [Fintype Ω'] [DecidableEq Ω']

theorem lie_diagonal_apply (A : Op Ω) (u : Ω → ℂ) (ω ω' : Ω) : ⁅A, diagonal u⁆ ω ω' = A ω ω' * (u ω' - u ω) := by
  rw [Ring.lie_def, Matrix.sub_apply, mul_diagonal, diagonal_mul]
  ring

/-- A query whose answer is `value ω` moves the operator `A` by at most `η`, whatever phase it makes of that answer. -/
def MovesAtMost (value : Ω → Y) (A : Op Ω) (η : ℝ) : Prop :=
  ∀ phase : Y → ℂ, (∀ y, ‖phase y‖ ≤ 1) → ⁅A, diagonal fun ω => phase (value ω)⁆.opNorm ≤ η

theorem MovesAtMost.nonneg {value : Ω → Y} {η : ℝ} (moves : MovesAtMost value A η) : 0 ≤ η :=
  (opNorm_nonneg _).trans (moves 0 (by simp))

theorem MovesAtMost.mono {value : Ω → Y} {η η' : ℝ} (moves : MovesAtMost value A η) (le : η ≤ η') :
    MovesAtMost value A η' := fun phase bounded => (moves phase bounded).trans le

theorem MovesAtMost.submatrix {value : Ω → Y} {η : ℝ} (moves : MovesAtMost value A η) {e : Ω' → Ω}
    (injective : e.Injective) : MovesAtMost (fun ω => value (e ω)) (A.submatrix e e) η := fun phase bounded => by
  refine (congrArg opNorm ?_).trans_le ((opNorm_submatrix_le _ injective injective).trans (moves phase bounded))
  ext
  simp only [lie_diagonal_apply, submatrix_apply]

theorem mul_proj_apply (A : Op Ω) (E : Ω → Prop) (ω ω' : Ω) [Decidable (E ω')] :
    (A * proj E) ω ω' = if E ω' then A ω ω' else 0 := by
  by_cases h : E ω' <;> simp [proj, h]

theorem opNorm_submatrix_mul_proj_le (A : Op Ω) (E : Ω → Prop) {e : Ω' → Ω} (injective : e.Injective) :
    (A.submatrix e e * proj fun ω => E (e ω)).opNorm ≤ (A * proj E).opNorm := by
  classical
  refine (congrArg opNorm ?_).trans_le (opNorm_submatrix_le _ injective injective)
  ext
  simp only [mul_proj_apply, submatrix_apply]

theorem lie_kronecker_fst (A : Op Ω) (B : Op Ω') (u : Ω → ℂ) :
    ⁅A ⊗ₖ B, diagonal fun r : Ω × Ω' => u r.1⁆ = ⁅A, diagonal u⁆ ⊗ₖ B := by
  ext
  simp only [lie_diagonal_apply, kroneckerMap_apply]
  ring

theorem lie_kronecker_snd (B : Op Ω') (A : Op Ω) (u : Ω → ℂ) :
    ⁅B ⊗ₖ A, diagonal fun r : Ω' × Ω => u r.2⁆ = B ⊗ₖ ⁅A, diagonal u⁆ := by
  ext
  simp only [lie_diagonal_apply, kroneckerMap_apply]
  ring

/-- An operator that is close to a multiple of the identity nearly commutes with everything. -/
theorem opNorm_lie_diagonal_le_sub_smul (A : Op Ω) (c : ℂ) (bounded : ∀ ω, ‖u ω‖ ≤ 1) :
    ⁅A, diagonal u⁆.opNorm ≤ 2 * (A - c • 1).opNorm := by
  have small : (diagonal u).opNorm ≤ 1 := opNorm_diagonal_le zero_le_one bounded
  have shift : ⁅A, diagonal u⁆ = (A - c • 1) * diagonal u - diagonal u * (A - c • 1) := by
    simp [Ring.lie_def, Matrix.sub_mul, Matrix.mul_sub]
  rw [shift, two_mul]
  exact (opNorm_sub_le _ _).trans (add_le_add (opNorm_mul_le_left _ small) (opNorm_mul_le_right small _))

/-- A query whose answer is constant outside the event `E` hardly moves an operator that nearly vanishes on `E`. This is the
first half of Step 4 in the proof of Lemma 5.9. -/
theorem movesAtMost_of_const_outside (hermitian : A.IsHermitian) {value : Ω → Y} (E : Ω → Prop) {y : Y}
    (const : ∀ ω, ¬E ω → value ω = y) : MovesAtMost value A (4 * (A * proj E).opNorm) := by
  intro phase bounded
  let U : Op Ω := diagonal fun ω => phase (value ω) - phase y
  have small : U.opNorm ≤ 2 := opNorm_diagonal_le zero_le_two fun ω =>
    (norm_sub_le _ _).trans (by linarith [bounded (value ω), bounded y])
  have supported : ⁅A, diagonal fun ω => phase (value ω)⁆ = A * proj E * U - U * (A * proj E)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_proj, hermitian.eq]
    ext ω ω'
    simp only [lie_diagonal_apply, U, proj, Matrix.sub_apply, mul_diagonal, diagonal_mul]
    by_cases h : E ω <;> by_cases h' : E ω' <;> simp only [h, h', const, not_false_eq_true, ite_true, ite_false] <;> ring
  have right := opNorm_mul_le_of_le (le_refl (A * proj E).opNorm) small
  have left := opNorm_mul_le_of_le small (opNorm_conjTranspose (A * proj E)).le
  rw [supported]
  exact (opNorm_sub_le _ _).trans (by linarith)

/-! ## With a register for the secret bit -/

theorem isHermitian_pauliFlip : pauliFlip.IsHermitian := conjTranspose_swap 0 1

omit [DecidableEq Ω] in
theorem opNorm_kronecker_flip_le (B : Op Ω) : (B ⊗ₖ pauliFlip).opNorm ≤ B.opNorm := by
  rw [opNorm_kronecker]
  exact mul_le_of_le_one_right (opNorm_nonneg B) ((opNorm_eq_norm _).trans_le (permMatrix_l2_opNorm_le _))

/-- A query whose answer does not depend on the bit moves `A ⊗ X` no more than it moves `A`. -/
theorem MovesAtMost.flip {value : Ω → Y} {η : ℝ} (moves : MovesAtMost value A η) :
    MovesAtMost (fun r => value r.1) (A ⊗ₖ pauliFlip) η := fun phase bounded => by
  rw [lie_kronecker_fst A pauliFlip fun ω => phase (value ω)]
  exact (opNorm_kronecker_flip_le _).trans (moves phase bounded)

/-- Inside an event on which `A` nearly vanishes, the answer may depend on the bit as well. -/
theorem movesAtMost_flip_of_const_outside (hermitian : A.IsHermitian) {E : Ω → Prop} {ε : ℝ}
    (vanishes : (A * proj E).opNorm ≤ ε) {value : Ω × F2 → Y} {y : Y} (const : ∀ r, ¬E r.1 → value r = y) :
    MovesAtMost value (A ⊗ₖ pauliFlip) (4 * ε) := by
  classical
  have factor : A ⊗ₖ pauliFlip * proj (fun r : Ω × F2 => E r.1) = (A * proj E) ⊗ₖ pauliFlip := by
    ext
    simp only [mul_proj_apply, kroneckerMap_apply, ite_mul, zero_mul]
  refine (movesAtMost_of_const_outside (isHermitian_kronecker hermitian isHermitian_pauliFlip) (fun r => E r.1) const).mono ?_
  rw [factor]
  exact mul_le_mul_of_nonneg_left ((opNorm_kronecker_flip_le _).trans vanishes) (by norm_num)

theorem IsAdversaryMatrix.of_movesAtMost {X : Type} {b : ℕ} {μ : Law Ω} {H : Ω → F2 → X → Str b} {α β : ℝ}
    (effect : IsEffect A) (start : 1 - α ≤ meanIn (lawKet μ) A)
    (moves : ∀ x, MovesAtMost (fun r => H r.1 r.2 x) (A ⊗ₖ pauliFlip) β) : IsAdversaryMatrix μ H α β A :=
  ⟨effect, start, fun x y => moves x (fun answer => bitSign (y ⬝ᵥ answer)) fun _ => by simp⟩

end QuantumMerkle
