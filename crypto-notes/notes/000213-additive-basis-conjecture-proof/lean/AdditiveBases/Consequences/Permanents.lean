import AdditiveBases.LinearForms
import Shared.LinearAlgebra.Permanent
/-!
# 7.2. Permanents

The permanent of a matrix with repeated rows is a coefficient in a product of linear forms, times factorials.
-/
noncomputable section
namespace AdditiveBases
open Finset Matrix MvPolynomial

section Coefficient
variable {κ σ R : Type*} [Fintype κ] [Fintype σ] [CommRing R]

/-- How often `ρ` takes each value. -/
def multiplicities (ρ : κ → σ) : σ →₀ ℕ := ∑ i, Finsupp.single (ρ i) 1

omit [Fintype σ] in
theorem multiplicities_apply [DecidableEq σ] (ρ : κ → σ) (s : σ) : multiplicities ρ s = #{i | ρ i = s} := by
  simp [multiplicities, Finsupp.single_apply]

theorem sum_multiplicities_smul {M : Type*} [AddCommMonoid M] (ρ : κ → σ) (f : σ → M) :
    ∑ s, multiplicities ρ s • f s = ∑ i, f (ρ i) := by
  classical
  simp [← sum_fiberwise' univ ρ f, multiplicities_apply]

/-- The coefficient of the monomial with exponents `α`, times the factorials of those exponents. -/
def scaledCoeff (α : σ →₀ ℕ) (f : MvPolynomial σ R) : R := (∏ s, (α s).factorial) • f.coeff α

theorem scaledCoeff_linearForm_mul (α : σ →₀ ℕ) (a : σ → R) (f : MvPolynomial σ R) :
    scaledCoeff α (linearForm a * f) = ∑ s, α s • (a s * scaledCoeff (α - Finsupp.single s 1) f) := by
  classical
  rw [scaledCoeff, linearForm_apply, Finset.sum_mul, coeff_sum, smul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_assoc, coeff_C_mul, coeff_X_mul']
  by_cases absent : α s = 0
  · simp [absent]
  have peel : ∏ t, (α t).factorial = α s * ∏ t, ((α - Finsupp.single s 1 : σ →₀ ℕ) t).factorial := by
    rw [Fintype.prod_eq_mul_prod_compl s, Fintype.prod_eq_mul_prod_compl s, ← mul_assoc]
    congr 1
    · simp [Nat.mul_factorial_pred absent]
    · exact prod_congr rfl fun t ht => by simp [show s ≠ t by simpa [eq_comm] using ht]
  rw [ite_eq_left (Finsupp.mem_support_iff.2 absent), peel, scaledCoeff, mul_smul, mul_smul_comm]

/-- If row `i` of a matrix is the coefficient of the variable `ρ i` in the forms `a j`, its permanent is a scaled coefficient
of their product. Both sides are expanded along the first form. -/
theorem permanent_eq_scaledCoeff [DecidableEq κ] (ρ : κ → σ) (a : κ → σ → R) :
    (of fun i j => a j (ρ i)).permanent = scaledCoeff (multiplicities ρ) (formProduct a univ) := by
  suffices numbered : ∀ (k : ℕ) (ρ : Fin k → σ) (a : Fin k → σ → R),
      (of fun i j => a j (ρ i)).permanent = scaledCoeff (multiplicities ρ) (formProduct a univ) by
    let e := (Fintype.equivFin κ).symm
    rw [← permanent_submatrix_equiv _ e e, multiplicities, formProduct, ← e.sum_comp, ← e.prod_comp]
    exact numbered _ (ρ ∘ e) (a ∘ e)
  intro k ρ a
  induction k with
  | zero => simp [permanent_isEmpty, scaledCoeff, multiplicities, formProduct]
  | succ k ih =>
    rw [permanent_succ_column _ 0, formProduct, Fin.prod_univ_succ, scaledCoeff_linearForm_mul, sum_multiplicities_smul]
    refine sum_congr rfl fun i _ => congrArg _ ?_
    rw [multiplicities, Fin.sum_univ_succAbove _ i, add_tsub_cancel_left]
    exact ih (ρ ∘ i.succAbove) (a ∘ Fin.succ)

end Coefficient

/-- Theorem 6.1 for `q = p`, in terms of permanents. The factorials `(p - 1)!` are nonzero in characteristic `p`. -/
theorem exists_permanent_ne_zero {E F : Type*} [Fintype E] [Field F] {p n : ℕ} [hp : Fact p.Prime] [CharP F p]
    {v : E → Fin n → F}
    (many : ∀ W : Submodule F (Fin n → F), W ≠ ⊤ → 2 * (p - 1) * codim W - 1 ≤ outside W (univ.val.map v)) :
    ∃ columns : Fin n × Fin (p - 1) → E, Function.Injective columns ∧ (of fun i j => v (columns j) i.1).permanent ≠ 0 := by
  classical
  obtain ⟨U, size, nonzero⟩ := exists_full_product (pow_one p).symm many
  have e : Fin n × Fin (p - 1) ≃ U := Fintype.equivOfCardEq (by simp [size, mul_comm])
  refine ⟨fun j => e j, Subtype.val_injective.comp e.injective, ?_⟩
  have rows : multiplicities (Prod.fst : Fin n × Fin (p - 1) → Fin n) = allExponents n (p - 1) := by
    simp [multiplicities, allExponents, Fintype.sum_prod_type]
  have forms : formProduct (fun j => v (e j)) univ = formProduct v U :=
    (e.prod_comp fun u => linearForm (v u)).trans (prod_coe_sort U fun u => linearForm (v u))
  have unit : ((p - 1).factorial : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p, hp.out.dvd_factorial]
    exact (Nat.sub_lt hp.out.pos one_pos).not_ge
  rw [permanent_eq_scaledCoeff Prod.fst fun j => v (e j), rows, forms]
  simp [scaledCoeff, unit, nonzero]

/-- **Corollary 7.2.** -/
theorem nonzero_permanent : NonzeroPermanent := by
  intro F _ p n _ hp M invertible
  have : Fact p.Prime := ⟨hp⟩
  have spans (k) : Submodule.span F (Set.range (M k).col) = ⊤ := by
    rw [← range_mulVecLin, LinearMap.range_eq_top]
    exact mulVec_surjective_iff_isUnit.2 (invertible k)
  exact exists_permanent_ne_zero fun W _ => (Nat.sub_le _ 1).trans (mul_codim_le_outside spans W)

end AdditiveBases
