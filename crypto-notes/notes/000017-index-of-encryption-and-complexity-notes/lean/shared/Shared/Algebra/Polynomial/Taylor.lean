import Shared.Algebra.Polynomial.Roots

/-! Taylor's formula with Hasse derivatives, which holds in every characteristic, and the orders of roots. -/

open Finset

namespace Polynomial

section Semiring
variable {R : Type*} [Semiring R] (k : ℕ) (f : R[X])

theorem hasseDeriv_hasseDeriv (l : ℕ) : hasseDeriv k (hasseDeriv l f) = (k + l).choose k • hasseDeriv (k + l) f :=
  LinearMap.congr_fun (hasseDeriv_comp k l) f

theorem iterate_derivative_eq_factorial_smul : derivative^[k] f = k.factorial • hasseDeriv k f :=
  (congrFun (factorial_smul_hasseDeriv k) f).symm

end Semiring

section CommSemiring
variable {R : Type*} [CommSemiring R]

/-- Taylor's formula. -/
theorem eval_add_eq_sum_hasseDeriv {f : R[X]} {n : ℕ} (hn : f.natDegree < n) (x y : R) :
    f.eval (x + y) = ∑ k ∈ range n, (hasseDeriv k f).eval x * y ^ k := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range' ((natDegree_taylor f x).trans_lt hn)]
  simp only [taylor_coeff]

end CommSemiring

variable {R : Type*} [CommRing R]

theorem eq_sum_hasseDeriv {f : R[X]} {n : ℕ} (hn : f.natDegree < n) (r : R) :
    f = ∑ k ∈ range n, C ((hasseDeriv k f).eval r) * (X - C r) ^ k := by
  have h := congrArg (taylor (-r)) (as_sum_range' (taylor r f) n ((natDegree_taylor f r).trans_lt hn))
  simpa only [taylor_taylor, neg_add_cancel, taylor_zero, map_sum, taylor_monomial, taylor_coeff, C_neg, ← sub_eq_add_neg] using h

/-- A root has multiplicity at least `n` exactly if the first `n` Hasse derivatives vanish there. -/
theorem X_sub_C_pow_dvd_iff_hasseDeriv {f : R[X]} {r : R} {n : ℕ} :
    (X - C r) ^ n ∣ f ↔ ∀ k < n, (hasseDeriv k f).eval r = 0 := by
  simp only [← taylor_coeff, ← X_pow_dvd_iff]
  refine ⟨fun ⟨g, h⟩ => ⟨taylor r g, by simp [h]⟩, fun ⟨g, h⟩ => ⟨taylor (-r) g, taylor_injective r ?_⟩⟩
  simp [h, taylor_taylor]

/-- A nonzero polynomial cannot vanish to orders that add up to more than its degree. -/
theorem sum_le_natDegree_of_hasseDeriv_eq_zero [IsDomain R] {f : R[X]} (hf : f ≠ 0) {s : Finset R} {m : R → ℕ}
    (h : ∀ a ∈ s, ∀ k < m a, (hasseDeriv k f).eval a = 0) : ∑ a ∈ s, m a ≤ f.natDegree :=
  (sum_le_sum fun a ha => (le_rootMultiplicity_iff hf).2 (X_sub_C_pow_dvd_iff_hasseDeriv.2 (h a ha))).trans
    (sum_rootMultiplicity_le_natDegree f s)

end Polynomial
