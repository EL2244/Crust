import Mathlib
import Foundations.Math.F2

/-! # Hasse derivatives of multivariate polynomials over `F2` -/

noncomputable section

namespace Pke

open MvPolynomial Finset

variable {σ : Type}

/-- The Taylor shift `p(Y) ↦ p(Y + Z)`; the result is viewed as a polynomial in `Z` whose coefficients are
polynomials in `Y`. -/
noncomputable def taylorShift : MvPolynomial σ F2 →ₐ[F2] MvPolynomial σ (MvPolynomial σ F2) :=
  aeval fun j => C (X j) + X j

/-- The Hasse derivative of order `i`, defined as the coefficient of `Z ^ i` in `p(Y + Z)`. -/
noncomputable def hasse (i : σ →₀ ℕ) : MvPolynomial σ F2 →ₗ[F2] MvPolynomial σ F2 :=
  (lcoeff (MvPolynomial σ F2) i).restrictScalars F2 ∘ₗ taylorShift.toLinearMap

theorem hasse_apply (i : σ →₀ ℕ) (p : MvPolynomial σ F2) : hasse i p = (taylorShift p).coeff i := rfl

variable [Fintype σ] [DecidableEq σ]

/-- The product over all coordinates of the binomial coefficients, reduced modulo two. -/
def mchoose (e i : σ →₀ ℕ) : F2 := ∏ j, ((e j).choose (i j) : F2)

/-- The multivariate binomial theorem. -/
theorem coeff_prod_C_add_X_pow {R : Type} [CommRing R] (a : σ → R) (e i : σ →₀ ℕ) :
    (∏ j, (C (a j) + X j : MvPolynomial σ R) ^ e j).coeff i =
      ∏ j, ((e j).choose (i j) : R) * a j ^ (e j - i j) := by
  have h : ∀ j, (C (a j) + X j : MvPolynomial σ R) ^ e j =
      ∑ m ∈ range (e j + 1), C (((e j).choose m : R) * a j ^ (e j - m)) * X j ^ m := fun j => by
    rw [add_comm, add_pow]
    refine sum_congr rfl fun m _ => ?_
    simp only [map_mul, map_pow, map_natCast]
    ring
  have h' : ∀ f : σ → ℕ, (∏ j, C (((e j).choose (f j) : R) * a j ^ (e j - f j)) * X j ^ f j : MvPolynomial σ R) =
      monomial (Finsupp.equivFunOnFinite.symm f) (∏ j, ((e j).choose (f j) : R) * a j ^ (e j - f j)) := fun f => by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), prod_mul_distrib, map_prod]
    rfl
  simp only [h, prod_univ_sum, h', coeff_sum, coeff_monomial, Equiv.symm_apply_eq]
  rw [sum_ite_eq']
  split_ifs with hi
  · rfl
  · simp only [Fintype.mem_piFinset, mem_range, not_forall] at hi
    obtain ⟨j, hj⟩ := hi
    refine (prod_eq_zero (mem_univ j) ?_).symm
    rw [Nat.choose_eq_zero_of_lt (by simpa using hj)]
    simp

omit [DecidableEq σ] in
theorem taylorShift_monomial (e : σ →₀ ℕ) (c : F2) :
    taylorShift (monomial e c) = C (C c) * ∏ j, (C (X j) + X j) ^ e j := by
  rw [taylorShift, aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem hasse_monomial (i e : σ →₀ ℕ) (c : F2) :
    hasse i (monomial e c) = monomial (e - i) (c * mchoose e i) := by
  rw [hasse_apply, taylorShift_monomial, coeff_C_mul, coeff_prod_C_add_X_pow, monomial_eq,
    Finsupp.prod_fintype _ _ (by simp), prod_mul_distrib, mchoose]
  simp only [map_mul, map_prod, map_natCast, mul_assoc, Finsupp.tsub_apply]

theorem hasse_zero (p : MvPolynomial σ F2) : hasse 0 p = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c => simp [hasse_monomial, mchoose]
  | add p q hp hq => rw [map_add, hp, hq]

/-- The formula for one Hasse derivative applied after another. -/
theorem hasse_hasse (i j : σ →₀ ℕ) (p : MvPolynomial σ F2) :
    hasse i (hasse j p) = mchoose (i + j) i • hasse (i + j) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    have h : mchoose e j * mchoose (e - j) i = mchoose (i + j) i * mchoose e (i + j) := by
      simp only [mchoose, ← prod_mul_distrib, ← Nat.cast_mul]
      refine prod_congr rfl fun x _ => congrArg _ ?_
      rw [Finsupp.add_apply, Finsupp.tsub_apply, mul_comm ((i x + j x).choose _), Nat.choose_symm_add,
        Nat.choose_mul (Nat.le_add_left _ _), Nat.add_sub_cancel]
    rw [hasse_monomial, hasse_monomial, hasse_monomial, smul_monomial, tsub_tsub, add_comm j i, mul_assoc, h,
      smul_eq_mul, mul_left_comm]
  | add p q hp hq => simp only [map_add, hp, hq, smul_add]

omit [Fintype σ] [DecidableEq σ] in
/-- Shifting by `Z` twice is the identity, since the characteristic is two. -/
theorem eval₂Hom_taylorShift_taylorShift (p : MvPolynomial σ F2) :
    eval₂Hom (taylorShift (σ := σ)).toRingHom X (taylorShift p) = C p := by
  refine congrArg (fun f : MvPolynomial σ F2 →+* MvPolynomial σ (MvPolynomial σ F2) => f p)
    (RingHom.ext fun _ => ?_ : (eval₂Hom (taylorShift (σ := σ)).toRingHom X).comp taylorShift.toRingHom = C)
  refine RingHom.congr_fun (ringHom_ext (fun r => ?_) fun j => ?_) _
  · simp [taylorShift]
  · simp [taylorShift, add_assoc, CharTwo.add_self_eq_zero]

omit [Fintype σ] in
theorem coeff_eval₂Hom_taylorShift (j : σ →₀ ℕ) (q : MvPolynomial σ (MvPolynomial σ F2)) :
    (eval₂Hom (taylorShift (σ := σ)).toRingHom X q).coeff j = ∑ x ∈ antidiagonal j, hasse x.2 (q.coeff x.1) := by
  induction q using MvPolynomial.induction_on' with
  | monomial e c =>
    have h : (e.prod fun i k => X i ^ k : MvPolynomial σ (MvPolynomial σ F2)) = monomial e 1 := by
      rw [monomial_eq, C_1, one_mul]
    rw [eval₂Hom_monomial, h, mul_comm, coeff_mul]
    refine sum_congr rfl fun x _ => ?_
    simp only [coeff_monomial]
    split_ifs
    · rw [one_mul]; rfl
    · simp
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, sum_add_distrib]

omit [Fintype σ] in
/-- A derivative on one factor of a product is transferred to the other factor. -/
theorem mul_hasse (j : σ →₀ ℕ) (p p' : MvPolynomial σ F2) :
    p * hasse j p' = ∑ x ∈ antidiagonal j, hasse x.2 (hasse x.1 p * p') := by
  have h := coeff_eval₂Hom_taylorShift j (C p' * taylorShift p)
  rw [map_mul, eval₂Hom_taylorShift_taylorShift, eval₂Hom_C, mul_comm, coeff_C_mul] at h
  simp only [coeff_C_mul, ← hasse_apply, mul_comm p'] at h
  exact h

theorem hasse_mul_hasse (c q : σ →₀ ℕ) (p p' : MvPolynomial σ F2) :
    hasse c p * hasse q p' =
      ∑ x ∈ antidiagonal q, mchoose (x.1 + c) x.1 • hasse x.2 (hasse (x.1 + c) p * p') := by
  simp only [mul_hasse q, hasse_hasse, smul_mul_assoc, map_smul]

/-- Taylor's formula in the reverse direction: a coefficient of `p` is expressed by the derivatives of `p`. -/
theorem C_coeff_eq_sum_hasse (m : σ →₀ ℕ) (p : MvPolynomial σ F2) (F : Finset (σ →₀ ℕ))
    (hF : ∀ i ∉ F, hasse i p = 0) :
    C (p.coeff m) = ∑ i ∈ F, hasse m (monomial i 1) * hasse i p := by
  have h : (eval₂Hom C fun j => C (X j) + X j).comp (taylorShift (σ := σ)).toRingHom =
      MvPolynomial.map C := by
    refine ringHom_ext (fun r => ?_) fun j => ?_
    · simp [taylorShift]
    · simp [taylorShift, ← add_assoc, CharTwo.add_self_eq_zero]
  have hp : taylorShift p = ∑ i ∈ F, monomial i (hasse i p) := by
    refine MvPolynomial.ext _ _ fun i => ?_
    simp only [coeff_sum, coeff_monomial, sum_ite_eq', ← hasse_apply]
    split_ifs with hi
    · rfl
    · exact hF i hi
  have h' := RingHom.congr_fun h p
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hp, map_sum] at h'
  rw [← coeff_map, ← h', coeff_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval₂Hom_monomial, coeff_C_mul, mul_comm, hasse_apply m, taylorShift_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp

end Pke
