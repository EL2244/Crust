import AndGates.Definitions
import Shared.Complexity.Math.F2

/-! # Ryser's formula in characteristic two -/

namespace AndGates

open Complexity Finset

/-- The sum of a product of `r` affine functions over the cube of dimension `r` is the permanent of their coefficients,
which in characteristic two is the determinant. -/
theorem sum_prod_affine_eq_det {R : Type} [CommRing R] [Algebra 𝔽₂ R] [CharP R 2] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) R) (x : Fin r → R) : ∑ s : Vec r, ∏ b, (x b + ∑ i, s i • M b i) = M.det := by
  induction r with
  | zero => simp
  | succ r ih =>
    let rest (s : Vec (r + 1)) : R := ∏ b : Fin r, (x b.succ + ∑ i, s i • M b.succ i)
    -- On either half `s i = c` of the cube, the product without its first factor sums to a minor.
    have halves (i : Fin (r + 1)) (h : 𝔽₂ → R) :
        ∑ s, h (s i) * rest s = (h 0 + h 1) * (M.submatrix Fin.succ i.succAbove).det := by
      rw [← (Fin.insertNthEquiv (fun _ => 𝔽₂) i).sum_comp, Fintype.sum_prod_type, ← F2.sum_univ h, sum_mul]
      refine sum_congr rfl fun c _ => ?_
      rw [← ih _ fun b => x b.succ + c • M b.succ i, mul_sum]
      simp [rest, Fin.sum_univ_succAbove _ i, add_assoc]
    calc _ = ∑ s, x 0 * rest s + ∑ i, ∑ s : Vec (r + 1), s i • M 0 i * rest s := by
          rw [sum_comm, ← sum_add_distrib]
          simp only [Fin.prod_univ_succ, add_mul, sum_mul, rest]
      _ = _ := by
          rw [halves 0 fun _ => x 0, CharTwo.add_self_eq_zero, zero_mul, zero_add, Matrix.det_succ_row_zero]
          exact sum_congr rfl fun i _ => by rw [halves i (· • M 0 i), CharTwo.neg_eq]; simp

end AndGates
