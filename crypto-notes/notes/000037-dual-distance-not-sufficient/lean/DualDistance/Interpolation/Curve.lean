import DualDistance.Background.Filtration
import DualDistance.Background.SquareField

/-!
# The Hermitian curve

The curve `w ^ r + w = t ^ (r + 1)`, its group law, and the weight of a function on it (Section 4.1). The paper takes a
basis of the monomials `tⁱ wʲ` with `j < r`. We allow all monomials, and `OnCurve.weightIn_le` shows that this gives the
same spaces.
-/

noncomputable section
namespace DualDistance
open SquareField

/-- The equation of the curve, in any ring. -/
def OnCurve {R : Type} [CommRing R] (r : ℕ) (t w : R) : Prop := w ^ r + w = t ^ (r + 1)

/-- The points of the curve over `F`. -/
@[ext] structure Curve (F : Type) [Field F] (r : ℕ) where
  t : F
  w : F
  onCurve : OnCurve r t w

variable (F : Type) [Field F] (r : ℕ)

/-- Polynomials in `t` and `w` by their *weight*. The monomial `tⁱ wʲ` has weight `r i + (r + 1) j`. -/
abbrev weightIn {R : Type} [CommRing R] [Algebra F R] (t w : R) : Filtration F R := .ofPair F t w r (r + 1)

namespace Curve

/-- `weight F r c` is the space of functions of weight at most `c` on the curve. -/
abbrev weight : Filtration F (Curve F r → F) := weightIn F r Curve.t Curve.w

variable {F r} [Fintype F]

instance : Fintype (Curve F r) :=
  Fintype.ofInjective (fun p => (p.t, p.w)) fun _ _ h => Curve.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

variable [SquareField F r]

instance : Mul (Curve F r) where
  mul p p' := ⟨p.t + p'.t, p.w + p'.w + p.t ^ r * p'.t, by
    have h := p.onCurve
    have h' := p'.onCurve
    simp only [OnCurve, pow_succ, SquareField.add_pow F, mul_pow, pow_pow] at *
    linear_combination h + h'⟩

instance : One (Curve F r) := ⟨⟨0, 0, by simp [OnCurve, SquareField.zero_pow F]⟩⟩

instance : Inv (Curve F r) := ⟨fun p => ⟨p.t, p.w ^ r, by rw [OnCurve, pow_pow, add_comm]; exact p.onCurve⟩⟩

@[simp] theorem mul_t (p p' : Curve F r) : (p * p').t = p.t + p'.t := rfl
@[simp] theorem mul_w (p p' : Curve F r) : (p * p').w = p.w + p'.w + p.t ^ r * p'.t := rfl
@[simp] theorem one_t : (1 : Curve F r).t = 0 := rfl
@[simp] theorem one_w : (1 : Curve F r).w = 0 := rfl
@[simp] theorem inv_t (p : Curve F r) : p⁻¹.t = p.t := rfl
@[simp] theorem inv_w (p : Curve F r) : p⁻¹.w = p.w ^ r := rfl

instance : Group (Curve F r) := by
  refine Group.ofLeftAxioms (fun a b c => ?_) (fun a => ?_) fun a => ?_
  · ext <;> simp only [mul_t, mul_w, SquareField.add_pow F] <;> ring
  · ext <;> simp [SquareField.zero_pow F]
  · ext
    · exact CharTwo.add_self_eq_zero a.t
    · rw [mul_w, inv_w, inv_t, a.onCurve, ← pow_succ, CharTwo.add_self_eq_zero, one_w]

/-- The only point with `w = 0` is the identity. -/
theorem w_ne_zero {p : Curve F r} (hp : p ≠ 1) : p.w ≠ 0 := fun hw =>
  hp <| Curve.ext (eq_zero_of_pow_eq_zero (n := r + 1) (by rw [← p.onCurve, hw, SquareField.zero_pow F, add_zero])) hw

end Curve
end DualDistance
