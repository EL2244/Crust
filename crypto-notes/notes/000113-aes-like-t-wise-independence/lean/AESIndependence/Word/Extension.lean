import AESIndependence.Angles.Functions

/-! # Restricting a function, and extending it by zero -/

noncomputable section
namespace AESIndependence.Word
open Finset Function
open scoped RealInnerProductSpace

variable {Ω Ω' : Type} [Fintype Ω] {e : Ω → Ω'}

/-- The restriction of a function along `e`. -/
def restrict (e : Ω → Ω') : EuclideanSpace ℝ Ω' →ₗ[ℝ] EuclideanSpace ℝ Ω :=
  ⟨⟨fun h => .toLp 2 fun x => h (e x), fun _ _ => rfl⟩, fun _ _ => rfl⟩

omit [Fintype Ω] in
@[simp] theorem restrict_apply (h : EuclideanSpace ℝ Ω') (x : Ω) : restrict e h x = h (e x) := rfl

open Classical in
/-- The extension of a function by zero along `e`. -/
def extendByZero (e : Ω → Ω') (f : EuclideanSpace ℝ Ω) : EuclideanSpace ℝ Ω' :=
  .toLp 2 fun y => ∑ x, if e x = y then f x else 0

theorem extendByZero_apply (he : Injective e) (f : EuclideanSpace ℝ Ω) (x : Ω) : extendByZero e f (e x) = f x := by
  classical simp [extendByZero, he.eq_iff]

theorem extendByZero_eq_zero (f : EuclideanSpace ℝ Ω) {y : Ω'} (hy : ∀ x, e x ≠ y) : extendByZero e f y = 0 := by
  simp [extendByZero, hy]

theorem restrict_extendByZero (he : Injective e) (f : EuclideanSpace ℝ Ω) : restrict e (extendByZero e f) = f :=
  PiLp.ext (extendByZero_apply he f)

variable [Fintype Ω']

theorem inner_extendByZero (f : EuclideanSpace ℝ Ω) (h : EuclideanSpace ℝ Ω') :
    ⟪extendByZero e f, h⟫ = ⟪f, restrict e h⟫ := by
  classical
  simp only [inner_eq_sum, extendByZero, sum_mul]
  rw [sum_comm]
  simp

/-- If restriction respects the action of two elements, then so does extension. -/
theorem map_extendByZero {G G' : Type} [Group G] [Group G'] {ρ : OrthRep G (EuclideanSpace ℝ Ω)}
    {ρ' : OrthRep G' (EuclideanSpace ℝ Ω')} {φ : G →* G'}
    (respects : ∀ g h, restrict e (ρ' (φ g) h) = ρ g (restrict e h)) (g : G) (f : EuclideanSpace ℝ Ω) :
    ρ' (φ g) (extendByZero e f) = extendByZero e (ρ g f) :=
  ext_inner_right ℝ fun h => by
    rw [OrthRep.inner_map_left, inner_extendByZero, inner_extendByZero, ← map_inv, respects, OrthRep.inner_map_left]

end AESIndependence.Word
