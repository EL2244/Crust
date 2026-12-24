import DegreeFalls.Regularity.Grading

/-!
# Partial derivatives

In characteristic `2` the derivative of a square is zero, so the partial derivatives of polynomials make sense modulo
the squares of the variables.
-/

namespace DegreeFalls
noncomputable section
open Finset

variable {k V G ι : Type} [CommRing k]

section
variable {R : Type} [CommRing R] [Algebra k R] (D : Derivation k R R)

/-- A derivation preserves an ideal that contains the derivatives of its generators. -/
theorem derivation_mem_span {A : Set R} (h : ∀ a ∈ A, D a ∈ Ideal.span A) {u : R} (hu : u ∈ Ideal.span A) :
    D u ∈ Ideal.span A := by
  induction hu using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => simp
  | add a b _ _ ha hb => simpa using add_mem ha hb
  | smul c a mem ha => simpa using add_mem (Ideal.mul_mem_left _ c ha) (Ideal.mul_mem_right (D c) _ mem)

/-- The product rule for any number of factors. -/
theorem derivation_prod [DecidableEq ι] (F : ι → R) (S : Finset ι) :
    D (∏ i ∈ S, F i) = ∑ i ∈ S, (∏ j ∈ S.erase i, F j) * D (F i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, D.leibniz, ih, sum_insert ha, erase_insert ha, add_comm, smul_eq_mul, smul_eq_mul, mul_sum]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm, prod_insert fun h => ha (mem_of_mem_erase h), mul_assoc]

end

namespace Λ
variable [CharP k 2]

/-- The partial derivative with respect to `v`. -/
def pderiv (v : V) : Derivation k (Λ k V) (Λ k V) :=
  Derivation.liftOfSurjective mk_surjective (d := MvPolynomial.pderiv v) fun _ hp => mk_eq_zero.2 <|
    derivation_mem_span _ (Set.forall_mem_range.2 fun _ => by simp [CharTwo.two_eq_zero]) (mk_eq_zero.1 hp)

theorem pderiv_mul (v : V) (a b : Λ k V) : pderiv v (a * b) = pderiv v a * b + a * pderiv v b := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm]

variable [DecidableEq V]

theorem pderiv_var (v v' : V) : pderiv v (var v' : Λ k V) = if v = v' then 1 else 0 := by
  rw [← mk_X, pderiv, Derivation.liftOfSurjective_apply]
  by_cases h : v = v' <;> simp [h]

theorem pderiv_monomial (v : V) (s : Finset V) :
    pderiv v (monomial s : Λ k V) = if v ∈ s then monomial (s.erase v) else 0 := by
  simp [monomial, derivation_prod, pderiv_var]

theorem pderiv_mem_piece [AddCommMonoid G] [PartialOrder G] [CanonicallyOrderedAdd G] {w : V → G} {T : Set G}
    {u : Λ k V} (hT : IsLowerSet T) (v : V) (hu : u ∈ piece k w T) : pderiv v u ∈ piece k w T := by
  refine map_mem_of_supported (pderiv v).toLinearMap hu fun s hs => ?_
  rw [Derivation.coeFn_coe, pderiv_monomial]
  split_ifs
  exacts [monomial_mem_supported (hT (degree_mono w (erase_subset v s)) hs), zero_mem _]

end Λ
end
end DegreeFalls
