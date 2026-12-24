import QuantumMerkle.Quantum.AdversaryMatrix
import Shared.Quantum.Mixed.Density
import Shared.LinearAlgebra.OperatorNormBounds
import Shared.Probability.Divergence.ChiSquared
import Shared.Probability.Divergence.Hellinger

/-! # The expectation of an operator, and the state of a distribution

Elementary rules for `⟨ψ|A|ψ⟩` and for `|μ⟩`. -/

namespace QuantumMerkle
open Matrix Shared.Quantum
open scoped Kronecker ComplexOrder
variable {Ω Ω' I : Type} [Fintype Ω] [Fintype Ω'] {A : Op Ω}

theorem meanIn_sub (ψ : Ket Ω) (A B : Op Ω) : meanIn ψ (A - B) = meanIn ψ A - meanIn ψ B := by
  simp only [meanIn, sub_mulVec, braket_sub_right, Complex.sub_re]

theorem meanIn_sum (ψ : Ket Ω) (s : Finset I) (A : I → Op Ω) : meanIn ψ (∑ i ∈ s, A i) = ∑ i ∈ s, meanIn ψ (A i) := by
  simp only [meanIn, sum_mulVec, braket_sum_right, Complex.re_sum]

theorem meanIn_smul (c : ℂ) (ψ : Ket Ω) (A : Op Ω) : meanIn (c • ψ) A = ‖c‖ ^ 2 * meanIn ψ A := by
  rw [meanIn, mulVec_smul, braket_smul_left, braket_smul_right, ← mul_assoc, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, meanIn]

theorem meanIn_submatrix (ψ : Ket Ω) (A : Op Ω) (e : Ω' ≃ Ω) : meanIn (ψ ∘ e) (A.submatrix e e) = meanIn ψ A := by
  simpa only [meanIn, ← expectation_ketbra] using! expectation_submatrix A (ketbra ψ ψ) e

theorem meanIn_one [DecidableEq Ω] (ψ : Ket Ω) : meanIn ψ 1 = normSq ψ := by rw [meanIn, one_mulVec, normSq_eq_re]

theorem meanIn_nonneg (ψ : Ket Ω) (positive : A.PosSemidef) : 0 ≤ meanIn ψ A := positive.re_dotProduct_nonneg ψ

theorem meanIn_le_opNorm {ψ : Ket Ω} (state : IsState ψ) (A : Op Ω) : meanIn ψ A ≤ A.opNorm :=
  (le_abs_self _).trans ((abs_re_star_dotProduct_mulVec_le A ψ).trans (by simp [state.norm₂_eq]))

theorem meanIn_le_normSq [DecidableEq Ω] (ψ : Ket Ω) (effect : IsEffect A) : meanIn ψ A ≤ normSq ψ := by
  simpa only [meanIn_sub, meanIn_one, sub_nonneg] using meanIn_nonneg ψ effect.le_one

theorem ofReal_meanIn (ψ : Ket Ω) (hermitian : A.IsHermitian) : (meanIn ψ A : ℂ) = braket ψ (A *ᵥ ψ) :=
  hermitian.ofReal_re_dotProduct_mulVec ψ

/-- In a product state, the expectation of a tensor product is the product of the expectations. -/
theorem meanIn_kronecker_tensorPi [Fintype I] [DecidableEq I] (χ : Ket Ω') (ψ : I → Ket Ω) (B : Op Ω') {A : I → Op Ω}
    (hermitian : ∀ i, (A i).IsHermitian) :
    meanIn (tensor χ fun x : I → Ω => ∏ i, ψ i (x i)) (B ⊗ₖ tensorPi A) = meanIn χ B * ∏ i, meanIn (ψ i) (A i) := by
  have product : braket (fun x : I → Ω => ∏ i, ψ i (x i)) (fun x => ∏ i, (A i *ᵥ ψ i) (x i)) =
      (∏ i, meanIn (ψ i) (A i) : ℝ) := by
    simp only [Complex.ofReal_prod, ofReal_meanIn _ (hermitian _), braket_def, Fintype.prod_sum, star_prod,
      Finset.prod_mul_distrib]
  rw [meanIn, kronecker_mulVec_tensor, braket_tensor, tensorPi_mulVec_prod, product, Complex.re_mul_ofReal]
  rfl

omit [Fintype Ω] in
theorem lawKet_pi [Fintype I] (μ : I → Law Ω) :
    lawKet (Law.pi μ) = fun x => ∏ i, lawKet (μ i) (x i) := by
  ext x
  simp only [lawKet, Law.mass_pi, Real.sqrt_prod _ fun i _ => (μ i).mass_nonneg (x i), Complex.ofReal_prod]

/-- The states of two distributions are at least as close as the distributions are in the sense of χ². -/
theorem normSq_lawKet_sub_le (μ : Law Ω) {ν : Law Ω} (positive : ∀ ω, 0 < ν.mass ω) :
    normSq (lawKet μ - lawKet ν) ≤ chiSq μ ν := by
  have support : μ.support ⊆ ν.support := fun ω _ => Law.mem_support.2 (positive ω).ne'
  refine le_of_eq_of_le ?_ ((two_mul_hellingerSq_le_klDiv support).trans (klDiv_le_chiSq support))
  rw [hellingerSq_eq_half_sum, mul_div_cancel₀ _ two_ne_zero]
  exact Finset.sum_congr rfl fun ω _ => by
    simp only [Pi.sub_apply, lawKet, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end QuantumMerkle
