import Shared.Quantum.Mixed.Density
import Shared.LinearAlgebra.Loewner
import Shared.LinearAlgebra.OperatorNormBounds

/-! # Averaging over the outcomes of a measurement

Both operators of the proof have the form `∑ j, B j ⊗ A j` for a POVM `A`: measure one register, and let the outcome
choose an operator on another. Such a sum inherits every bound that the `B j` have in common. -/

namespace QuantumMerkle
open Matrix Shared.Quantum
open scoped Kronecker ComplexOrder MatrixOrder
variable {ι κ J P : Type}

/-! ## Measuring many registers -/

theorem sum_tensorPi [Fintype J] [Fintype P] [DecidableEq P] (A : P → J → Op κ) :
    ∑ D : P → J, tensorPi (fun p => A p (D p)) = tensorPi fun p => ∑ j, A p j := by
  ext x y
  simp only [Matrix.sum_apply, tensorPi_apply, Fintype.prod_sum]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype J]

/-- One POVM on each register makes a POVM on all of them. -/
theorem isPOVM_tensorPi [Fintype P] [DecidableEq P] {A : P → J → Op κ} (hA : ∀ p, IsPOVM (A p)) :
    IsPOVM fun D : P → J => tensorPi fun p => A p (D p) where
  posSemidef D := by
    choose R root using fun p => ((hA p).posSemidef (D p)).exists_eq_conjTranspose_mul_self
    simpa only [root, conjTranspose_tensorPi, tensorPi_mul] using posSemidef_conjTranspose_mul_self (tensorPi R)
  sum_eq_one := by simp only [sum_tensorPi, (hA _).sum_eq_one, tensorPi_one]

/-! ## What an average inherits -/

variable {A : J → Op κ} {B : J → Op ι}

theorem sum_one_kronecker (hA : IsPOVM A) : ∑ j, (1 : Op ι) ⊗ₖ A j = 1 := by
  rw [← one_kronecker_one, ← hA.sum_eq_one]
  exact (map_sum (kroneckerBilinear (R := ℂ) (1 : Op ι)) A _).symm

theorem posSemidef_sum_kronecker (hA : IsPOVM A) (hB : ∀ j, (B j).PosSemidef) : (∑ j, B j ⊗ₖ A j).PosSemidef :=
  posSemidef_sum _ fun j _ => (hB j).kronecker (hA.posSemidef j)

theorem sum_kronecker_le (hA : IsPOVM A) {c : ℝ} (hB : ∀ j, B j ≤ c • 1) : ∑ j, B j ⊗ₖ A j ≤ c • 1 := by
  rw [← sum_one_kronecker hA, Finset.smul_sum]
  exact Finset.sum_le_sum fun j _ => (kronecker_le_kronecker_right (hB j) (hA.posSemidef j)).trans_eq (smul_kronecker ..)

/-- An average of operators between `0` and `1` lies between `0` and `1`. -/
theorem isEffect_sum_kronecker (hA : IsPOVM A) (hB : ∀ j, IsEffect (B j)) : IsEffect (∑ j, B j ⊗ₖ A j) := by
  refine ⟨posSemidef_sum_kronecker hA fun j => (hB j).posSemidef, Matrix.le_iff.1 ?_⟩
  simpa using sum_kronecker_le hA (B := B) (c := 1) fun j => by simpa using Matrix.le_iff.2 (hB j).le_one

/-- **Inequality (5.5).** -/
theorem opNorm_sum_kronecker_le (hA : IsPOVM A) {c : ℝ} (hc : 0 ≤ c) (hB : ∀ j, (B j).opNorm ≤ c) :
    (∑ j, B j ⊗ₖ A j).opNorm ≤ c := by
  choose R root using fun j => (hA.posSemidef j).exists_eq_conjTranspose_mul_self
  have cauchySchwarz := opNorm_sum_mul_le .univ (fun j => (1 : Op ι) ⊗ₖ (R j)ᴴ) fun j => B j ⊗ₖ R j
  simp only [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, conjTranspose_conjTranspose, Matrix.one_mul,
    ← root, sum_one_kronecker hA] at cauchySchwarz
  have squares : (∑ j, ((B j)ᴴ * B j) ⊗ₖ A j).opNorm ≤ c ^ 2 := by
    rw [(posSemidef_sum_kronecker hA fun j => posSemidef_conjTranspose_mul_self (B j)).opNorm_le_iff_le_smul_one (sq_nonneg c)]
    exact sum_kronecker_le hA fun j => (opNorm_le_iff_conjTranspose_mul_self_le hc).1 (hB j)
  grw [cauchySchwarz, squares, opNorm_one_le]
  simp [hc]

theorem isEffect_submatrix {C : Op κ} (hC : IsEffect C) {e : ι → κ} (injective : e.Injective) :
    IsEffect (C.submatrix e e) :=
  ⟨hC.posSemidef.submatrix e, submatrix_one (α := ℂ) e injective ▸ hC.le_one.submatrix e⟩

end QuantumMerkle
