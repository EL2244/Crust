import Shared.Algebra.Hamming

/-! # The Hamming distance between permutations -/

namespace HyperbolicNonsofic

open Equiv

variable {W : Type} [Fintype W] [DecidableEq W] (a b c : Perm W)

/-- The number of points at which two permutations differ. -/
abbrev disagree : ℕ := hammingDist ⇑a ⇑b

theorem disagree_comm : disagree a b = disagree b a := hammingDist_comm ..

theorem disagree_triangle : disagree a c ≤ disagree a b + disagree b c := hammingDist_triangle ..

theorem disagree_mul_left : disagree (c * a) (c * b) = disagree a b :=
  hammingDist_comp (fun _ => c) fun _ => c.injective

theorem disagree_mul_right : disagree (a * c) (b * c) = disagree a b := hammingDist_comp_equiv c a b

theorem disagree_inv : disagree a⁻¹ b⁻¹ = disagree a b := by
  rw [← disagree_mul_left _ _ a, ← disagree_mul_right _ _ b, mul_inv_cancel, one_mul, inv_mul_cancel_right,
    disagree_comm]

end HyperbolicNonsofic
