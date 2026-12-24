import PadDescent
/-! Two hypotheses of the simulation theorems, in the form that the instance meets. -/
open Finset Polynomial
namespace AesProofSig

/-- A hypothesis of shown_unif: nonzero coins make eq(rho, top) nonzero. The other, that monomials are a basis, is basis_ok. -/
theorem eqv_top {L : Type} [Field L] {κ : ℕ} (ρ : Fin κ → L) (h : ∀ i, ρ i ≠ 0) : eqv ρ (fun _ => true) ≠ 0 := by
  simpa [eqv, prod_eq_zero_iff] using h
/-- Any polynomials N_i of degree exactly i are independent (monomial or Cantor basis). -/
theorem basis_ok {S : Type} [Field S] {l : ℕ} (N : Fin l → S[X]) (h : ∀ i, (N i).degree = i.1) :
    LinearIndependent S N ∧ ∀ i, (N i).natDegree < l := by
  refine ⟨Fintype.linearIndependent_iff.2 fun g hg => ?_, fun i => by rw [natDegree_eq_of_degree_eq_some (h i)]; exact i.2⟩
  by_contra ne
  push Not at ne
  classical
  obtain ⟨j, hj, hm⟩ := exists_max_image (univ.filter fun i => g i ≠ 0) id (by simpa [Finset.Nonempty] using ne)
  have := congrArg (coeff · j.1) hg
  simp only [finsetSum_coeff, coeff_smul, smul_eq_mul, coeff_zero] at this
  rw [sum_eq_single j (fun i _ hi => ?_) (by simp)] at this
  · exact mul_ne_zero (by simpa using hj) (coeff_ne_zero_of_eq_degree (h j)) this
  · by_cases z : g i = 0
    · simp [z]
    · rw [coeff_eq_zero_of_degree_lt, mul_zero]
      rw [h i]; exact_mod_cast lt_of_le_of_ne (hm i (by simpa using z)) hi
end AesProofSig
#print axioms AesProofSig.basis_ok
