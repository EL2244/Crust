import Tanner.Definitions

/-!
# `SL₂` and the projective line

Mathlib lets a matrix act on the column `(y, 1)`, and so on the point `y`, from the left. The paper's steps act on the
row `(y, 1)` from the right, which is the action of the transpose.
-/

noncomputable section

namespace Tanner
open Matrix MulOpposite OnePoint
open scoped MatrixGroups

variable {K : Type} [Field K]

/-! ## The group -/

namespace SL₂

@[simp] theorem coe_upper (b : K) : (upper b : Matrix (Fin 2) (Fin 2) K) = !![1, b; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.transvection_coe]

@[simp] theorem coe_lower (c : K) : (lower c : Matrix (Fin 2) (Fin 2) K) = !![1, 0; c, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.transvection_coe]

theorem det_eq (g : SL(2, K)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := (det_fin_two _).symm.trans g.det_coe

end SL₂

namespace ProjectiveLine
variable [DecidableEq K]

/-! ## Fixed points -/

/-- The finite fixed points of `g` are the roots of a quadratic. -/
theorem smul_coe_eq_self_iff (g : GL (Fin 2) K) (y : K) :
    g • (y : OnePoint K) = y ↔ g 1 0 * y ^ 2 + (g 1 1 - g 0 0) * y - g 0 1 = 0 := by
  simp [← GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff, GeneralLinearGroup.fixpointPolynomial]

/-- A fractional linear map with three fixed points is the identity. -/
theorem smul_eq_self_of_three {g : GL (Fin 2) K} {x y z : OnePoint K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : g • x = x) (hy : g • y = y) (hz : g • z = z) (w : OnePoint K) : g • w = w := by
  have scalar : g 1 0 = 0 ∧ g 1 1 = g 0 0 ∧ g 0 1 = 0 := by
    cases x <;> cases y <;> cases z <;>
      simp only [smul_coe_eq_self_iff, smul_infty_eq_self_iff, ne_eq, coe_eq_coe] at hxy hxz hyz hx hy hz <;> grind
  cases w <;> simp [smul_coe_eq_self_iff, smul_infty_eq_self_iff, scalar]

/-! ## The action from the right -/

instance : MulAction SL(2, K)ᵐᵒᵖ (OnePoint K) :=
  .compHom _ <| SpecialLinearGroup.toGL.comp <|
    .mk' (fun g : SL(2, K)ᵐᵒᵖ => g.unop.transpose) fun _ _ => Subtype.ext (transpose_mul ..)

theorem op_smul_def (g : SL(2, K)) (x : OnePoint K) : op g • x = g.transpose.toGL • x := rfl

theorem op_smul_infty (g : SL(2, K)) : op g • (∞ : OnePoint K) = divide (g 0 0) (g 0 1) := by
  by_cases h : g 0 1 = 0 <;> simp [op_smul_def, smul_infty_eq_ite, divide, h]

theorem op_smul_coe (g : SL(2, K)) (y : K) :
    op g • (y : OnePoint K) = divide (g 0 0 * y + g 1 0) (g 0 1 * y + g 1 1) := by
  by_cases h : g 0 1 * y + g 1 1 = 0 <;> simp [op_smul_def, smul_some_eq_ite, divide, h]

end ProjectiveLine

end Tanner
