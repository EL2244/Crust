import Mathlib

/-!
# Conjugates and commutators

The conventions are those of the paper: `x ^ᶜ y = y⁻¹ x y`, and `bracket x y = x⁻¹ (x ^ᶜ y)` is the commutator `[x, y]`.
Mathlib's are the opposite ones.
-/
namespace FourSphere

open scoped commutatorElement

variable {G H : Type} [Group G] [Group H] {x y z : G}

/-- The conjugate of `x` by `y`. -/
def conjBy (x y : G) : G := y⁻¹ * x * y

@[inherit_doc] scoped infixl:75 " ^ᶜ " => conjBy

/-- The commutator `[x, y]`. -/
def bracket (x y : G) : G := x⁻¹ * x ^ᶜ y

@[simp] theorem conjBy_one (x : G) : x ^ᶜ 1 = x := by simp [conjBy]

@[simp] theorem one_conjBy (y : G) : 1 ^ᶜ y = 1 := by simp [conjBy]

theorem conjBy_mul (x y z : G) : x ^ᶜ (y * z) = x ^ᶜ y ^ᶜ z := by simp [conjBy, mul_assoc]

theorem mul_conjBy (x y z : G) : (x * y) ^ᶜ z = x ^ᶜ z * y ^ᶜ z := by simp [conjBy, mul_assoc]

theorem inv_conjBy (x y : G) : x⁻¹ ^ᶜ y = (x ^ᶜ y)⁻¹ := by simp [conjBy, mul_assoc]

theorem zpow_conjBy (x y : G) (n : ℤ) : (x ^ n) ^ᶜ y = (x ^ᶜ y) ^ n := map_zpow (MulAut.conj y).symm x n

@[simp] theorem conjBy_conjBy_inv (x y : G) : x ^ᶜ y ^ᶜ y⁻¹ = x := by simp [← conjBy_mul]

@[simp] theorem conjBy_inv_conjBy (x y : G) : x ^ᶜ y⁻¹ ^ᶜ y = x := by simp [← conjBy_mul]

@[simp] theorem map_conjBy (f : G →* H) (x y : G) : f (x ^ᶜ y) = f x ^ᶜ f y := by simp [conjBy]

@[simp] theorem map_bracket (f : G →* H) (x y : G) : f (bracket x y) = bracket (f x) (f y) := by simp [bracket]

@[simp] theorem mk_conjBy_mk (x y : G) (x' y' : H) : (x, x') ^ᶜ (y, y') = (x ^ᶜ y, x' ^ᶜ y') := rfl

theorem bracket_eq_commutator (x y : G) : bracket x y = ⁅x⁻¹, y⁻¹⁆ := by
  simp [bracket, conjBy, commutatorElement_def, mul_assoc]

theorem conjBy_eq_self : x ^ᶜ y = x ↔ Commute y x := by
  rw [conjBy, mul_assoc, inv_mul_eq_iff_eq_mul]
  exact eq_comm

theorem bracket_eq_one : bracket x y = 1 ↔ Commute y x := by rw [bracket, inv_mul_eq_one, eq_comm, conjBy_eq_self]

theorem _root_.Commute.conjBy_eq (h : Commute y x) : x ^ᶜ y = x := conjBy_eq_self.2 h

theorem _root_.Commute.conjBy_right (hx : Commute z x) (hy : Commute z y) : Commute z (x ^ᶜ y) :=
  (hy.inv_right.mul_right hx).mul_right hy

theorem _root_.Commute.bracket_right (hx : Commute z x) (hy : Commute z y) : Commute z (bracket x y) :=
  hx.inv_right.mul_right (hx.conjBy_right hy)

theorem _root_.Commute.conjBy_both (h : Commute x y) (z : G) : Commute (x ^ᶜ z) (y ^ᶜ z) := by
  show _ = _
  rw [← mul_conjBy, ← mul_conjBy, h.eq]

end FourSphere
