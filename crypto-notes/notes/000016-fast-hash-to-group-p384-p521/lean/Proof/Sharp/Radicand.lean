import Proof.FourthRoot.Code
import Proof.Sharp.SquareCount

/-! # The fourth-root map: the radicand q is not a constant times a square -/
namespace HashToGroup.Proof
open NistP Finset Stepanov
open Polynomial hiding C
open scoped Classical

variable {C : Curve}

theorem p_ne_two : C.p ≠ 2 := by have := C.p_mod_four; omega

namespace ConstsFourth
variable (k : ConstsFourth C)

theorem K_ne_zero : k.K ≠ 0 := by
  rw [k.K_eq]
  exact mul_ne_zero (neg_ne_zero.2 C.three_ne_zero') (pow_ne_zero _ k.Binv_ne_zero)

private theorem K_mul_b_sq : k.K * (C.b : C.F) ^ 2 = -432 := by
  rw [k.K_eq, ← k.B_eq]
  linear_combination -432 * (k.B * k.Binv + 1) * k.Binv_eq

theorem K_add_108_ne_zero : k.K + 108 ≠ 0 := fun h => by
  have h2 := C.two_ne_zero'
  have h3 := C.three_ne_zero'
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 4 h3))
    (pow_ne_zero 2 k.toConsts.eta_ne_zero) ?_
  linear_combination 108 * k.eta_sq - (C.b : C.F) ^ 2 * h + k.K_mul_b_sq

/-- The radicand q divided by B, as a polynomial in s. -/
noncomputable def qMonic : C.F[X] :=
  ((1 - X) ^ 2 + 16 * X) ^ 3 + Polynomial.C k.K * X * (1 - X) * (1 - X) ^ 3

theorem eval_qMonic (s : C.F) : k.B * k.qMonic.eval s = k.q s := by
  simp only [qMonic, q, eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C, eval_ofNat]

theorem natDegree_qMonic : k.qMonic.natDegree = 6 := by
  have : k.qMonic = (X ^ 2 + 14 * X + 1) ^ 3 + Polynomial.C k.K * X * (X - 1) ^ 4 := by
    unfold qMonic; ring
  rw [this]
  compute_degree!

private theorem const_ne_zero : (2 ^ 13 * k.K * (k.K + 108) : C.F) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ C.two_ne_zero') k.K_ne_zero) k.K_add_108_ne_zero

/-- A double root of q can only be 1 or -1. -/
private theorem combination : ∃ U V, U * k.qMonic + V * derivative k.qMonic
    = X ^ 4 * (Polynomial.C (2 ^ 13 * k.K * (k.K + 108)) * (X ^ 2 - 1)) := by
  let K := Polynomial.C k.K
  let y : C.F[X] := (1 - X) ^ 2
  let u := 3 * (K + 96) * y + 2 * (K ^ 2 + 144 * K + 4032) * X
  let v := -(K + 96) * y ^ 2 - (K ^ 2 + 144 * K + 4224) * y * X - 384 * (K + 112) * X ^ 2
  refine ⟨u * (X ^ 2 - 1) - 3 * v, X * v, ?_⟩
  simp only [qMonic, derivative_add, derivative_mul, derivative_pow, derivative_sub, derivative_one,
    derivative_X, derivative_C, derivative_ofNat, map_mul, map_add, map_pow, map_ofNat, map_natCast,
    u, v, y, K]
  push_cast
  ring

theorem not_isConstSq_qMonic : ¬IsConstSq k.qMonic := by
  obtain ⟨U, V, h⟩ := k.combination
  have hg : (Polynomial.C (2 ^ 13 * k.K * (k.K + 108)) * (X ^ 2 - 1)).natDegree = 2 := by
    rw [natDegree_C_mul k.const_ne_zero, ← C_1, natDegree_X_pow_sub_C]
  exact not_isConstSq_of_combination (by simp [qMonic]) (ne_zero_of_natDegree_gt (hg ▸ two_pos))
    (by rw [hg, k.natDegree_qMonic]; norm_num) h

/-- The radicand q(z^2) (e true) or q(-z^2), as a polynomial in z. -/
noncomputable def qPoly (e : Bool) : C.F[X] :=
  let S : C.F[X] := if e then X ^ 2 else -X ^ 2
  Polynomial.C k.B * (((1 - S) ^ 2 + 16 * S) ^ 3 + Polynomial.C k.K * S * (1 - S) * (1 - S) ^ 3)

theorem qPoly_eq (e : Bool) :
    k.qPoly e = Polynomial.C k.B * k.qMonic.comp (if e then X ^ 2 else -X ^ 2) := by
  simp [qPoly, qMonic]

theorem eval_qPoly (e : Bool) (z : C.F) : (k.qPoly e).eval z = k.q (if e then z ^ 2 else -z ^ 2) := by
  rw [qPoly_eq, eval_C_mul, eval_comp, k.eval_qMonic]
  cases e <;> simp

theorem natDegree_qPoly (e : Bool) : (k.qPoly e).natDegree = 12 := by
  rw [qPoly_eq, natDegree_C_mul k.B_ne_zero, natDegree_comp, k.natDegree_qMonic]
  cases e <;> simp

theorem not_isConstSq_qPoly (e : Bool) : ¬IsConstSq (k.qPoly e) := by
  obtain ⟨U, V, h⟩ := k.combination
  obtain ⟨a, ha, hS⟩ : ∃ a : C.F, a ^ 2 = 1 ∧
      (if e then X ^ 2 else -X ^ 2 : C.F[X]) = Polynomial.C a * X ^ 2 := by
    cases e
    · exact ⟨-1, by ring, by simp⟩
    · exact ⟨1, by ring, by simp⟩
  have h0 : a ≠ 0 := fun e => by simp [e] at ha
  have hκ := mul_ne_zero (mul_ne_zero C.two_ne_zero' h0) k.const_ne_zero
  generalize 2 ^ 13 * k.K * (k.K + 108) = κ at h hκ
  have hg : (Polynomial.C (2 * a * κ) * (X ^ 4 - 1)).natDegree = 4 := by
    rw [natDegree_C_mul hκ, ← C_1, natDegree_X_pow_sub_C]
  have hd := k.natDegree_qPoly e
  rw [qPoly_eq, hS, natDegree_C_mul k.B_ne_zero] at hd
  rw [qPoly_eq, hS]
  refine not_isConstSq_C_mul k.B_ne_zero (not_isConstSq_of_combination (m := 9)
    (U := 2 * Polynomial.C a * X * U.comp (Polynomial.C a * X ^ 2)) (V := V.comp (Polynomial.C a * X ^ 2))
    (by simp [qMonic, eval_comp]) (ne_zero_of_natDegree_gt (hg ▸ four_pos)) (by rw [hg, hd]; norm_num) ?_)
  have h' := congrArg (·.comp (Polynomial.C a * X ^ 2)) h
  have ha' : Polynomial.C a ^ 2 = 1 := by rw [← map_pow, ha, map_one]
  simp only [add_comp, mul_comp, pow_comp, sub_comp, X_comp, C_comp, one_comp] at h'
  simp only [derivative_comp, derivative_mul, derivative_C, derivative_X_pow, map_mul, map_ofNat,
    map_natCast]
  push_cast
  linear_combination 2 * Polynomial.C a * X * h' + 2 * Polynomial.C a * Polynomial.C κ * X ^ 9
    * ((Polynomial.C a ^ 4 + Polynomial.C a ^ 2 + 1) * X ^ 4 - (Polynomial.C a ^ 2 + 1)) * ha'

end ConstsFourth
end HashToGroup.Proof
