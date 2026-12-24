import Validator.ValidatorProofs.Base
import Validator.ValidatorParts.Appr
open Finset
namespace ByteValidator
/-- The weight of row j in word k. -/
def ApW.p5 (w : ApW) (j k : ℕ) : F := (w.a5 (Pi.single j 1))[k]!
theorem ApW.a5_get (w : ApW) (nu : ℕ → F) (k : ℕ) : (w.a5 nu)[k]! = ∑ j ∈ range 185, nu j * w.p5 j k := by
  have e : ∀ {i} (x : F), i < 185 → ∑ j ∈ range 185, nu j * ((Pi.single j 1 : ℕ → F) i * x) = nu i * x := fun x h => by
    simp [Pi.single_apply, h]
  simp only [ApW.p5, ApW.a5, tab_get', sum_eq]
  split_ifs
  · simp only [mul_add, sum_add_distrib, mul_sum]
    rw [e _ (by omega), sum_comm]
    exact congrArg _ (sum_congr rfl fun i m => (e _ (by have := mem_range.mp m; omega)).symm)
  · simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i m => (e _ (by have := mem_range.mp m; omega)).symm
  all_goals simp
end ByteValidator
