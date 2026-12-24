import NistP.Spec.Count
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement

/-! # Curves y^2 = x^3 - 3x + b of odd order over a prime field with p = 3 mod 4 -/
namespace HashToGroup.Proof
open NistP

/-- A smooth curve y^2 = x^3 - 3x + b over the field with p > 3 elements, p = 3 mod 4, with an odd number n of
points. -/
structure Curve where
  p : ℕ
  b : ℕ
  n : ℕ
  p_prime : p.Prime
  three_lt_p : 3 < p
  p_mod_four : p % 4 = 3
  disc_ne : (4 * (-3) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0
  card_eq : Nat.card (Pt (-3 : ZMod p) b) = n
  n_odd : n % 2 = 1

namespace Curve
variable (C : Curve)

instance : Fact C.p.Prime := ⟨C.p_prime⟩
instance : NeZero C.p := ⟨C.p_prime.ne_zero⟩

/-- The base field. -/
abbrev F := ZMod C.p
/-- The group of points. -/
abbrev Point := Pt (-3 : C.F) (C.b : C.F)

noncomputable instance : Fintype C.Point := Fintype.ofFinite _

theorem n_pos : 0 < C.n := by have := C.n_odd; omega

theorem two_ne_zero' : (2 : C.F) ≠ 0 := fun e => by
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 C.p).1 (by exact_mod_cast e))
  have := C.three_lt_p
  omega

theorem three_ne_zero' : (3 : C.F) ≠ 0 := fun e => by
  have := Nat.le_of_dvd three_pos ((ZMod.natCast_eq_zero_iff 3 C.p).1 (by exact_mod_cast e))
  have := C.three_lt_p
  omega

theorem twelve_ne_zero : (12 : C.F) ≠ 0 := by
  rw [show (12 : C.F) = 2 * 2 * 3 by norm_num]
  exact mul_ne_zero (mul_ne_zero C.two_ne_zero' C.two_ne_zero') C.three_ne_zero'

variable {C}

/-- A pair of field elements that satisfies the equation is a point. -/
theorem exists_isAff_of_eqn {x y : C.F} (h : y ^ 2 = x ^ 3 + (-3) * x + C.b) :
    ∃ P : C.Point, IsAff P x y := exists_isAff_of_disc C.two_ne_zero' C.disc_ne h

/-- No point has order two. -/
theorem two_smul_ne_zero {P : C.Point} (h : P ≠ 0) : 2 • P ≠ 0 := fun e => by
  have := prime_dvd_card Nat.prime_two h e
  have := C.n_odd
  rw [C.card_eq] at *
  omega

theorem two_mul_y_ne_zero {P : C.Point} {x y : C.F} (h : IsAff P x y) : 2 * y ≠ 0 := fun e =>
  two_smul_ne_zero h.ne_zero (by rw [two_nsmul]; exact h.add_self_eq_zero_iff.2 e)

/-- The cubic has no root in the field. -/
theorem cubic_ne_zero (x : C.F) : x ^ 3 + (-3) * x + C.b ≠ 0 := fun e => by
  obtain ⟨P, h⟩ := exists_isAff_of_eqn (C := C) (x := x) (y := 0) (by rw [e]; ring)
  exact two_mul_y_ne_zero h (mul_zero _)

end Curve
end HashToGroup.Proof
