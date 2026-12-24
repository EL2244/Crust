import Shared.LinearAlgebra.Determinant

/-! # Vandermonde matrices on any finite set of points -/

open Finset Function

namespace Matrix

variable {ι R : Type*} [CommRing R] [IsDomain R] {k : ℕ}

/-- Weights on `k` distinct points whose first `k` moments vanish are all zero. -/
theorem eq_zero_of_forall_sum_mul_pow_eq_zero {s : Finset ι} {x c : ι → R} (hx : Set.InjOn x s)
    (h : ∀ d < #s, ∑ i ∈ s, c i * x i ^ d = 0) {i : ι} (hi : i ∈ s) : c i = 0 := by
  let e := s.equivFin.symm
  have := eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := fun j => x (e j)) (v := fun j => c (e j))
    (hx.injective.comp e.injective) fun d =>
      (e.sum_comp fun i => c i * x i ^ (d : ℕ)).trans ((s.sum_coe_sort fun i => c i * x i ^ (d : ℕ)).trans (h d d.2))
  simpa using congrFun this (e.symm ⟨i, hi⟩)

/-- Up to `k` distinct points of the moment curve in dimension `k` are linearly independent. -/
theorem linearIndependent_momentCurve [Fintype ι] {x : ι → R} (hx : Injective x) (hk : Fintype.card ι ≤ k) :
    LinearIndependent R fun i (d : Fin k) => x i ^ (d : ℕ) :=
  Fintype.linearIndependent_iff.2 fun c hc i => eq_zero_of_forall_sum_mul_pow_eq_zero (s := univ)
    (fun _ _ _ _ e => hx e) (fun d hd => by simpa using congrFun hc ⟨d, hd.trans_le hk⟩) (mem_univ i)

end Matrix
