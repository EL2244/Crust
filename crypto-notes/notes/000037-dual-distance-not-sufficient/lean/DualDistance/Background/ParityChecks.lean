import DualDistance.Definitions
import Shared.Complexity.Math.F2

/-!
# Parity checks

A parity check is a combination of the equations in which every variable cancels. The dual distance is large if there is
no short one.
-/

namespace DualDistance.System
open Complexity Finset Matrix
variable {S : System} {D : ℝ}

theorem mem_star_iff {e : Fin S.M} {x : Fin S.N} : e ∈ S.star x ↔ x ∈ S.vars e := by simp [star, vars]

/-- The dual distance is at least `D` if and only if there is no parity check of `D` or fewer equations. -/
theorem dualDistanceAtLeast_iff : S.DualDistanceAtLeast D ↔ ∀ v, v ᵥ* S.A = 0 → hammingNorm v ≤ D → v = 0 := by
  simp only [DualDistanceAtLeast, linearIndepOn_finset_iff, vecMul_eq_sum]
  constructor
  · intro h v check short
    ext e
    by_contra he
    exact he (h {e | v e ≠ 0} short v ((sum_filter_of_ne fun _ _ => left_ne_zero_of_smul).trans check) e
      (by simpa using he))
  · intro h T small c check e he
    have short : hammingNorm (fun e => if e ∈ T then c e else 0) ≤ #T := card_le_card fun e => by simp +contextual
    have zero := h (fun e => if e ∈ T then c e else 0) (by simpa [row] using check) ((Nat.cast_le.2 short).trans small)
    simpa [he] using congrFun zero e

/-- A set of equations is not a parity check if some variable is in exactly one of them. -/
theorem dualDistanceAtLeast_of_unique
    (h : ∀ T : Finset (Fin S.M), T.Nonempty → #T ≤ D → ∃ x, ∃! e, e ∈ T ∧ x ∈ S.vars e) : S.DualDistanceAtLeast D := by
  refine dualDistanceAtLeast_iff.2 fun v check short => funext fun e₀ => by_contra fun he₀ => ?_
  obtain ⟨x, e, he, unique⟩ := h {e | v e ≠ 0} ⟨e₀, by simpa using he₀⟩ short
  simp only [vars, mem_filter, mem_univ, true_and] at he unique
  have : (v ᵥ* S.A) x = v e * S.A e x := Fintype.sum_eq_single e fun e' ne => by_contra fun h =>
    ne (unique e' ⟨left_ne_zero_of_mul h, F2.eq_one_of_ne_zero (right_ne_zero_of_mul h)⟩)
  rw [check, he.2, mul_one] at this
  exact he.1 this.symm

end DualDistance.System
