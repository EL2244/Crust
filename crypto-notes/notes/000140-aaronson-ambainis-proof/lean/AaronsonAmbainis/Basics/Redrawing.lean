import AaronsonAmbainis.Definitions.ProductSpaces
import Shared.Probability.Product

/-! # Drawing coordinates again -/

noncomputable section
namespace AaronsonAmbainis
open Finset Function

variable {Ω : ProductSpace}

/-- The point that agrees with `y` where `s` is true, and with `x` elsewhere. -/
def hybrid (x y : Ω) (s : Ω.Coord → Bool) : Ω := fun i => if s i then y i else x i

/-- Two independent points stay independent if they exchange a fixed set of coordinates. -/
theorem ex_exchange (s : Ω.Coord → Bool) (φ : Ω → Ω → ℝ) :
    (Ω.law.ex fun x => Ω.law.ex fun y => φ (hybrid x y s) (hybrid y x s)) = Ω.law.ex fun x => Ω.law.ex (φ x) := by
  have involutive : Involutive fun p : Ω × Ω => (hybrid p.1 p.2 s, hybrid p.2 p.1 s) := fun p => by
    ext i <;> cases h : s i <;> simp [hybrid, h]
  rw [← Law.ex_prod _ _ fun p => φ (hybrid p.1 p.2 s) (hybrid p.2 p.1 s), ← Law.ex_prod _ _ fun p => φ p.1 p.2,
    Law.ex_eq_sum_mass, Law.ex_eq_sum_mass]
  refine Fintype.sum_bijective _ involutive.bijective _ _ fun p => ?_
  simp only [Law.mass_prod, ProductSpace.law, Law.mass_pi, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => by cases h : s i <;> simp [hybrid, h, mul_comm]

theorem ex_coord (i : Ω.Coord) (φ : Ω.Value i → ℝ) : (Ω.law.ex fun x => φ (x i)) = (Ω.marginal i).ex φ :=
  Law.ex_pi_apply _ i φ

/-- `E φ(x, x⁽ⁱ⁾)`, where `x⁽ⁱ⁾` is `x` with coordinate `i` drawn again. -/
def exRedraw (i : Ω.Coord) (φ : Ω → Ω → ℝ) : ℝ := Ω.law.ex fun x => (Ω.marginal i).ex fun v => φ x (update x i v)

section
variable (i : Ω.Coord)

theorem meanChange_eq (f : Ω → ℝ) : meanChange f i = exRedraw i fun x x' => |f x - f x'| := rfl

theorem exRedraw_mono {φ ψ : Ω → Ω → ℝ} (h : ∀ x v, φ x (update x i v) ≤ ψ x (update x i v)) :
    exRedraw i φ ≤ exRedraw i ψ :=
  Law.ex_mono _ fun x => Law.ex_mono _ (h x)

theorem exRedraw_add (φ ψ : Ω → Ω → ℝ) : (exRedraw i fun x x' => φ x x' + ψ x x') = exRedraw i φ + exRedraw i ψ := by
  simp only [exRedraw, Law.ex_add]

theorem exRedraw_const_mul (c : ℝ) (φ : Ω → Ω → ℝ) : (exRedraw i fun x x' => c * φ x x') = c * exRedraw i φ := by
  simp only [exRedraw, Law.ex_const_mul]

theorem exRedraw_sum {J : Type} (s : Finset J) (φ : J → Ω → Ω → ℝ) :
    (exRedraw i fun x x' => ∑ j ∈ s, φ j x x') = ∑ j ∈ s, exRedraw i (φ j) := by
  simp only [exRedraw, Law.ex_sum]

/-- The pairs `(x, x⁽ⁱ⁾)` and `(x⁽ⁱ⁾, x)` have the same distribution. -/
theorem exRedraw_symm (φ : Ω → Ω → ℝ) : (exRedraw i fun x x' => φ x' x) = exRedraw i φ := by
  have one (x y : Ω) : hybrid x y (· = i) = update x i (y i) := by
    funext j
    obtain rfl | h := eq_or_ne j i <;> simp [hybrid, *]
  simpa only [exRedraw, ← ex_coord, one, update_self, update_idem, update_eq_self] using
    ex_exchange (· = i) fun x y => φ x (update x i (y i))

theorem exRedraw_left (φ : Ω → ℝ) : (exRedraw i fun x _ => φ x) = Ω.law.ex φ := by simp only [exRedraw, Law.ex_const]

theorem exRedraw_right (φ : Ω → ℝ) : (exRedraw i fun _ x' => φ x') = Ω.law.ex φ :=
  (exRedraw_symm i fun x _ => φ x).trans (exRedraw_left i φ)

end

theorem meanChange_nonneg (f : Ω → ℝ) (i : Ω.Coord) : 0 ≤ meanChange f i :=
  Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => abs_nonneg _

/-- Half of the change is downward. -/
theorem meanChange_eq_two_mul_fall (f : Ω → ℝ) (i : Ω.Coord) :
    meanChange f i = 2 * exRedraw i fun x x' => max (f x - f x') 0 := by
  rw [two_mul, meanChange_eq]
  nth_rewrite 2 [← exRedraw_symm]
  rw [← exRedraw_add]
  congr 1
  funext x x'
  rcases le_total (f x) (f x') with h | h
  · simp [h, abs_of_nonpos]
  · simp [h, abs_of_nonneg]

end AaronsonAmbainis
