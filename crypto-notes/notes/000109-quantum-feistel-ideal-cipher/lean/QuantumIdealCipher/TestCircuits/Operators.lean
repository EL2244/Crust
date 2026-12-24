import QuantumIdealCipher.TestCircuits.Basic
import Shared.Probability.Fourier.CharacterSums
import Shared.Quantum.Operators

/-! # The operator of a test circuit

It is unitary, and the operator of the inverse circuit is its adjoint. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
variable {C W : Type} [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] {n : ℕ}

/-! ## The Hadamard basis -/

/-- The sign `(-1)^a`. -/
def phase : AddChar F2 ℂ := .zmodChar 2 neg_one_sq

@[simp] theorem phase_one : phase 1 = -1 := pow_one _

/-- The Hadamard gate. -/
def hadamardBit : Op F2 := of fun a b => (if a * b = 0 then 1 else -1) / (√2 : ℝ)

theorem fourier_eq : (fourier n : Op (W → Word n)) = tensorPi fun _ => tensorPi fun _ => hadamardBit := rfl

theorem hadamardBit_apply (a b : F2) : hadamardBit a b = phase (a * b) / (√2 : ℝ) := by
  rw [hadamardBit, of_apply]
  rcases F2.eq_zero_or_one (a * b) with h | h <;> simp [h]

theorem conjTranspose_hadamardBit : hadamardBitᴴ = hadamardBit := by
  ext a b
  simp only [hadamardBit, conjTranspose_apply, of_apply, mul_comm b]
  split_ifs <;> simp

theorem hadamardBit_mul_self : hadamardBit * hadamardBit = 1 := by
  have two : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := mod_cast Real.mul_self_sqrt zero_le_two
  ext a b
  simp only [Matrix.mul_apply, Complexity.F2.sum_univ, hadamardBit_apply, div_mul_div_comm, two]
  rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl <;> norm_num

theorem conjTranspose_fourier : (fourier n : Op (W → Word n))ᴴ = fourier n := by
  simp only [fourier_eq, conjTranspose_tensorPi, conjTranspose_hadamardBit]

theorem fourier_mul_self : (fourier n * fourier n : Op (W → Word n)) = 1 := by
  simp only [fourier_eq, tensorPi_mul, hadamardBit_mul_self, tensorPi_one]

theorem isUnitary_fourier : IsUnitary (fourier n : Op (W → Word n)) := by
  rw [IsUnitary, IsIsometry, conjTranspose_fourier, fourier_mul_self]

/-- The entries of the Hadamard transform are signs, up to a common factor. -/
theorem fourier_apply (χ x : W → Word n) :
    fourier n χ x = phase (∑ i, χ i ⬝ᵥ x i) * (((√2 : ℝ) : ℂ)⁻¹ ^ n) ^ Fintype.card W := by
  simp only [fourier_eq, tensorPi_apply, hadamardBit_apply, div_eq_mul_inv, Finset.prod_mul_distrib,
    phase.map_sum_eq_prod, dotProduct, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The basis in which tests of one kind read the words. -/
def TestKind.basis (n : ℕ) : TestKind → Op (W → Word n)
  | .equality => 1
  | .uniformity => fourier n

theorem TestKind.conjTranspose_basis (kind : TestKind) : (kind.basis n : Op (W → Word n))ᴴ = kind.basis n := by
  cases kind
  exacts [conjTranspose_one, conjTranspose_fourier]

theorem TestKind.basis_mul_self (kind : TestKind) : (kind.basis n * kind.basis n : Op (W → Word n)) = 1 := by
  cases kind
  exacts [mul_one _, fourier_mul_self]

theorem TestKind.isUnitary_basis (kind : TestKind) : IsUnitary (kind.basis n : Op (W → Word n)) := by
  rw [IsUnitary, IsIsometry, conjTranspose_basis, basis_mul_self]

/-! ## Steps and circuits -/

namespace Step

/-- A linear step makes no tests, and is counted with the equality steps. -/
def kind : Step C W → TestKind
  | .linear _ _ => .equality
  | .test kind _ _ => kind

/-- In the right basis, a step is a classical reversible computation that tests sums of words for zero. -/
def classical (n : ℕ) (S : Step C W) : Equiv.Perm (C × (W → Word n)) := S.perm fun _ x a => combine x a = 0

theorem op_eq (S : Step C W) :
    S.op n = (1 : Op C) ⊗ₖ S.kind.basis n * basisMap (S.classical n) * (1 : Op C) ⊗ₖ S.kind.basis n := by
  rcases S with ⟨π, M⟩ | ⟨_ | _, tree, stays⟩
  all_goals
    simp only [kind, TestKind.basis, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
    rfl

theorem isUnitary_op (S : Step C W) : IsUnitary (S.op n) := by
  have basis := (isUnitary_one (ι := C)).kronecker (S.kind.isUnitary_basis (W := W) (n := n))
  rw [op_eq]
  exact (basis.mul (isIsometry_basisMap (Equiv.injective _))).mul basis

theorem op_inv (S : Step C W) : S.inv.op n = (S.op n)ᴴ := by
  have kind : S.inv.kind = S.kind := by cases S <;> rfl
  simp only [op_eq, kind, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, TestKind.conjTranspose_basis,
    conjTranspose_basisMap, Matrix.mul_assoc]
  rfl

end Step

namespace TestCircuit

@[simp] theorem op_nil : op n ([] : TestCircuit C W) = 1 := rfl

theorem op_cons (S : Step C W) (T : TestCircuit C W) : op n (S :: T) = T.op n * S.op n := rfl

theorem op_singleton (S : Step C W) : op n [S] = S.op n := Matrix.one_mul _

theorem op_append (T T' : TestCircuit C W) : op n (T ++ T') = T'.op n * T.op n := by
  induction T with
  | nil => simp
  | cons S T ih => rw [List.cons_append, op_cons, ih, op_cons, Matrix.mul_assoc]

theorem isUnitary_op (T : TestCircuit C W) : IsUnitary (T.op n) := by
  induction T with
  | nil => exact isUnitary_one
  | cons S T ih => exact ih.mul S.isUnitary_op

theorem op_inv (T : TestCircuit C W) : T.inv.op n = (T.op n)ᴴ := by
  induction T with
  | nil => simp
  | cons S T ih => rw [inv_cons, op_append, ih, op_singleton, Step.op_inv, op_cons, conjTranspose_mul]

end TestCircuit

end QuantumIdealCipher
