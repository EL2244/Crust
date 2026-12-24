import PermutedCodes.FunctionField.Degree
import Shared.Algebra.Polynomial.Lagrange
import Shared.Algebra.Polynomial.Taylor

/-!
# Bounds on poles

The poles of the coefficients of a polynomial stay bounded when it is multiplied out or shifted.
-/

noncomputable section

namespace PermutedCodes.Tower

open Finset Place Polynomial

variable {K F : Type} [Field K] [Field F] [Algebra K F] {P : Place K F} {m n : ℤ}

/-- Bounded poles of the roots give bounded poles of the coefficients. -/
theorem coeff_nodal_mem {ι : Type} {v : ι → F} (hm : m ≤ 0) (hv : ∀ i, v i ∈ P.atLeast m) (s : Finset ι) (k : ℕ) :
    (Lagrange.nodal s v).coeff k ∈ P.atLeast (#s * m) := by
  induction s using Finset.cons_induction generalizing k with
  | empty => by_cases k0 : k = 0 <;> simp [Lagrange.nodal, coeff_one, k0, P.one_mem]
  | cons i s hi ih =>
    rw [Lagrange.nodal, prod_cons, sub_mul, coeff_sub, coeff_C_mul, card_cons, Nat.cast_succ, add_mul]
    refine Submodule.sub_mem _ ?_ (mem_of_le (Place.mul_mem (hv i) (ih k)) (by omega))
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul]; exact mem_of_le (ih k) (by omega)

/-- Shifting a polynomial by `w` changes a coefficient by a combination of the higher ones. -/
theorem coeff_taylor_sub_mem {p : F[X]} {w : F} {ℓ k : ℕ} (hp : p ∈ degreeLT F ℓ) (hm : m ≤ 0) (hw : w ∈ P.atLeast m)
    (higher : ∀ i > k, p.coeff i ∈ P.atLeast n) : (taylor w p).coeff k - p.coeff k ∈ P.atLeast (n + ℓ * m) := by
  have degree : (hasseDeriv k p).natDegree < ℓ + 1 := by
    have := mem_degreeLT_succ.1 (degreeLT_mono ℓ.le_succ hp)
    have := natDegree_hasseDeriv_le p k
    omega
  rw [taylor_coeff, eval_eq_sum_range' degree, sum_range_succ',
    show (hasseDeriv k p).coeff 0 * w ^ 0 = p.coeff k by simp [hasseDeriv_coeff], add_sub_cancel_right]
  refine Submodule.sum_mem _ fun i hi => Place.mul_mem ?_ (mem_of_le (Place.pow_mem hw _) (mul_le_mul_of_nonpos_right ?_ hm))
  · rw [hasseDeriv_coeff, ← nsmul_eq_mul]
    exact nsmul_mem (higher _ (by omega)) _
  · have := mem_range.1 hi
    omega

end PermutedCodes.Tower
