import Theorems.Curve.Jacobian
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
The number of points of a Weierstrass curve, by elementary counting: a curve over a field with `q` elements has at
most `2 q + 1` points, and a curve and its quadratic twist have `2 q + 2` points together.
-/
namespace Standards
open WeierstrassCurve Finset

variable {F : Type} [Field F] {a b : F}

/-- A solution of the equation with `2 y ≠ 0` is a point, whatever the discriminant. -/
theorem nonsingular_of_two_mul_ne_zero {x y : F} (h : y ^ 2 = x ^ 3 + a * x + b)
    (hy : 2 * y ≠ 0) : (short a b).Nonsingular x y := by
  rw [Affine.nonsingular_iff]
  refine ⟨(short_equation_iff x y).2 h, .inr fun e => hy ?_⟩
  simp [Weierstrass.toAffine] at e
  linear_combination e

/-- Coordinates of a point. -/
private def solution : Pt a b → Option (Σ x : F, {y : F // y ^ 2 = x ^ 3 + a * x + b})
  | .zero => none
  | .some x y h => some ⟨x, y, (short_equation_iff x y).1 h.1⟩

private theorem solution_injective : Function.Injective (solution (a := a) (b := b)) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) e <;> simp only [solution, reduceCtorEq] at e
  · rfl
  · obtain ⟨rfl, e⟩ := Sigma.mk.inj (Option.some.inj e)
    obtain rfl : y = y' := congrArg Subtype.val (eq_of_heq e)
    rfl

variable [Fintype F] [DecidableEq F]

instance : Finite (Pt a b) := Finite.of_injective _ solution_injective

omit [Fintype F] [DecidableEq F] in
theorem card_sqrts_le (c : F) : Nat.card {y : F // y ^ 2 = c} ≤ 2 := by
  classical
  by_cases h : ∃ y : F, y ^ 2 = c
  · obtain ⟨y, rfl⟩ := h
    have : {z : F | z ^ 2 = y ^ 2} = (({y, -y} : Finset F) : Set F) := by
      ext z; simp [sq_eq_sq_iff_eq_or_eq_neg]
    change Nat.card {z : F | z ^ 2 = y ^ 2} ≤ 2
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact Finset.card_le_two
  · have : IsEmpty {y : F // y ^ 2 = c} := ⟨fun y => h ⟨y.1, y.2⟩⟩
    simp

omit [DecidableEq F] in
/-- A curve over a field with `q` elements has at most `2 q + 1` points. -/
theorem Pt.card_le : Nat.card (Pt a b) ≤ 2 * Fintype.card F + 1 := by
  refine (Nat.card_le_card_of_injective _ solution_injective).trans ?_
  rw [Finite.card_option, Nat.card_sigma]
  have := Finset.sum_le_card_nsmul univ
    (fun x : F => Nat.card {y : F // y ^ 2 = x ^ 3 + a * x + b}) 2 fun x _ => card_sqrts_le _
  rw [Finset.card_univ, smul_eq_mul] at this
  omega

omit [Fintype F] in
/-- A finite point killed by a prime `q` has order `q`, which divides the number of points. -/
theorem prime_dvd_card {q : ℕ} (hq : q.Prime) {P : Pt a b} (h0 : P ≠ 0) (h : q • P = 0) :
    q ∣ Nat.card (Pt a b) := by
  have := Fact.mk hq
  exact addOrderOf_eq_prime h h0 ▸ addOrderOf_dvd_natCard P

namespace Weierstrass
variable (W : Weierstrass F)

/-- The quadratic twist, if `d` is not a square. -/
def twist (d : F) : Weierstrass F := ⟨W.a * d ^ 2, W.b * d ^ 3⟩

omit [Fintype F] [DecidableEq F] in
theorem smooth_twist [h : W.Smooth] {d : F} (hd : d ≠ 0) : (W.twist d).Smooth :=
  ⟨h.two, by
    rw [show 4 * (W.twist d).a ^ 3 + 27 * (W.twist d).b ^ 2 = (4 * W.a ^ 3 + 27 * W.b ^ 2) * d ^ 6 by
      simp only [twist]; ring]
    exact mul_ne_zero h.disc (pow_ne_zero _ hd)⟩

theorem card_eq_sum (h2 : (2 : F) ≠ 0) :
    (Nat.card W.Point : ℤ) = Fintype.card F + 1 + ∑ x : F, quadraticChar F (x ^ 3 + W.a * x + W.b) := by
  have hc : ringChar F ≠ 2 := fun e => h2 (by
    have := ringChar.Nat.cast_ringChar (R := F); rw [e] at this; exact_mod_cast this)
  let e : W.Point ≃ Option (Σ x : F, {y : F // y ^ 2 = x ^ 3 + W.a * x + W.b}) :=
    { toFun := fun | ⟨none, _⟩ => none | ⟨some (x, y), h⟩ => some ⟨x, y, h⟩
      invFun := fun | none => ⟨none, trivial⟩ | some ⟨x, y, h⟩ => ⟨some (x, y), h⟩
      left_inv := by rintro ⟨_ | ⟨x, y⟩, h⟩ <;> rfl
      right_inv := by rintro (_ | ⟨x, y, h⟩) <;> rfl }
  rw [Nat.card_congr e, Finite.card_option, Nat.card_sigma]
  have (x : F) : (Nat.card {y : F // y ^ 2 = x ^ 3 + W.a * x + W.b} : ℤ)
      = quadraticChar F (x ^ 3 + W.a * x + W.b) + 1 := by
    rw [← quadraticChar_card_sqrts hc, Set.toFinset_card, Nat.card_eq_fintype_card]; rfl
  push_cast
  simp only [this, Finset.sum_add_distrib]
  simp; ring

theorem card_add_card_twist (h2 : (2 : F) ≠ 0) {d : F} (hs : ¬IsSquare d) :
    Nat.card W.Point + Nat.card (W.twist d).Point = 2 * Fintype.card F + 2 := by
  have hd0 : d ≠ 0 := fun e => hs (e ▸ IsSquare.zero)
  have hχ : quadraticChar F d = -1 := quadraticChar_neg_one_iff_not_isSquare.2 hs
  have key : ∑ x : F, quadraticChar F (x ^ 3 + W.a * d ^ 2 * x + W.b * d ^ 3)
      = -∑ x : F, quadraticChar F (x ^ 3 + W.a * x + W.b) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ d hd0), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.mulLeft₀_apply, show (d * x) ^ 3 + W.a * d ^ 2 * (d * x) + W.b * d ^ 3
      = d ^ 3 * (x ^ 3 + W.a * x + W.b) by ring, map_mul, map_pow, hχ]
    ring
  zify
  rw [card_eq_sum _ h2, card_eq_sum _ h2, twist, key]; ring

end Weierstrass
end Standards
