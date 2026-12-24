import Proof.FourthRoot.Distance
import Proof.Weil.Statement

/-! # From the bound for all shifts to the sum over the finite points -/
namespace HashToGroup.Proof
open NistP Finset

variable {C : Curve}

theorem CharBound.at {K : ℝ} (h : CharBound C K) (c : C.F) : CharBoundAt C c K := by
  intro ψ _
  have := h c ψ
  classical
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : C.Point))] at this
  have h0 : xchi c (0 : C.Point) = 0 := rfl
  rw [h0, Int.cast_zero, zero_mul, zero_add] at this
  convert this using 3 with P hP
  cases P with
  | zero => exact absurd rfl (ne_of_mem_erase hP)
  | some x y hn => simp only [xchi, xOf]

end HashToGroup.Proof
