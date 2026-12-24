import Mathlib

/-!
# Lemma 3.1: three consequences of the braid relation
-/

open scoped commutatorElement

namespace RelationGap

variable {Γ : Type} [Group Γ] {x y : Γ}

/-- The braid relation. -/
def Braid (x y : Γ) : Prop := x * y * x = y * x * y

namespace Braid

protected theorem eq (h : Braid x y) : x * y * x = y * x * y := h

protected theorem symm (h : Braid x y) : Braid y x := Eq.symm h

theorem map {Q : Type} [Group Q] (h : Braid x y) (f : Γ →* Q) : Braid (f x) (f y) := by
  simpa [Braid] using congrArg f h.eq

/-- **(a)** The two elements are conjugate. -/
theorem conj (h : Braid x y) : x * y * x * (x * y)⁻¹ = y := by rw [h.eq]; group

theorem pow_eq_one (h : Braid x y) {n : ℕ} (hx : x ^ n = 1) : y ^ n = 1 := by
  rw [← h.conj, conj_pow, hx, mul_one, mul_inv_cancel]

theorem cube_eq (h : Braid x y) : (x * y) ^ 3 = (x * y * x) ^ 2 :=
  calc (x * y) ^ 3 = x * y * x * (y * x * y) := by simp [pow_succ, mul_assoc]
    _ = (x * y * x) ^ 2 := by rw [← h.eq, pow_two]

theorem cube_comm (h : Braid x y) : (x * y) ^ 3 = (y * x) ^ 3 := by rw [h.cube_eq, h.symm.cube_eq, h.eq]

/-- **(a)** The element (xy)³ commutes with x, and by symmetry with y. -/
theorem commute (h : Braid x y) : Commute x ((x * y) ^ 3) :=
  calc x * (x * y) ^ 3 = x * (y * x) ^ 3 := by rw [h.cube_comm]
    _ = (x * y) ^ 3 * x := by simp [pow_succ, mul_assoc]

/-- **(b)** Three steps of the plait are a commutator of two full twists. -/
theorem plait (h : Braid x y) : (x * y⁻¹) ^ 3 = ⁅x ^ 2, y ^ 2⁆ := by
  have move : x⁻¹ * y⁻¹ * x = y * x⁻¹ * y⁻¹ :=
    calc x⁻¹ * y⁻¹ * x = y * (y * x * y)⁻¹ * x := by group
      _ = y * x⁻¹ * y⁻¹ := by rw [← h.eq]; group
  calc (x * y⁻¹) ^ 3 = x ^ 2 * (x⁻¹ * y⁻¹ * x) * y⁻¹ * x * y⁻¹ := by simp [pow_succ, mul_assoc]
    _ = x ^ 2 * (y * x⁻¹ * y⁻¹) * y⁻¹ * x * y⁻¹ := by rw [move]
    _ = x ^ 2 * y * (x⁻¹ * y⁻¹ * x) ^ 2 * y⁻¹ := by simp [pow_succ, mul_assoc]
    _ = x ^ 2 * y * (y * x⁻¹ * y⁻¹) ^ 2 * y⁻¹ := by rw [move]
    _ = ⁅x ^ 2, y ^ 2⁆ := by simp [commutatorElement_def, pow_succ, mul_assoc]

theorem cube_eq_sq (h : Braid x y) : (x * y) ^ 3 = (x ^ 2 * y) ^ 2 :=
  calc (x * y) ^ 3 = x * (y * x * y) * x * y := by simp [pow_succ, mul_assoc]
    _ = (x ^ 2 * y) ^ 2 := by rw [← h.eq]; simp [pow_succ, mul_assoc]

/-- **(c)** If x³ = 1, then (xy)³ is both (x⁻¹y)² and its inverse (y⁻¹x)². -/
theorem cube_sq (h : Braid x y) (hx : x ^ 3 = 1) : ((x * y) ^ 3) ^ 2 = 1 := by
  have inv {w : Γ} (hw : w ^ 3 = 1) : w ^ 2 = w⁻¹ := eq_inv_of_mul_eq_one_left (by rwa [← pow_succ])
  calc ((x * y) ^ 3) ^ 2 = (x * y) ^ 3 * (y * x) ^ 3 := by rw [pow_two, ← h.cube_comm]
    _ = (x⁻¹ * y) ^ 2 * (y⁻¹ * x) ^ 2 := by rw [h.cube_eq_sq, h.symm.cube_eq_sq, inv hx, inv (h.pow_eq_one hx)]
    _ = 1 := by simp [pow_succ, mul_assoc]

theorem eq_of_commute (h : Braid x y) (hc : Commute x y) : x = y :=
  mul_left_cancel (h.eq.trans (by rw [← hc.eq]))

end Braid

end RelationGap
