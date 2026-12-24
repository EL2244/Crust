import ConstantNoise.Definitions.Compression
import Shared.Probability.Basic

/-! # The front and the back of a vector -/

namespace ConstantNoise
variable {α : Type} {a b : ℕ}

@[simp] theorem front_append (x : Fin a → α) (y : Fin b → α) : front (Fin.append x y) = x := funext (Fin.append_left x y)

@[simp] theorem back_append (x : Fin a → α) (y : Fin b → α) : back (Fin.append x y) = y := funext (Fin.append_right x y)

@[simp] theorem append_front_back (x : Fin (a + b) → α) : Fin.append (front x) (back x) = x := Fin.append_castAdd_natAdd

theorem ex_unif_append (φ : Str (a + b) → ℝ) :
    (unif _).ex φ = (unif (Str a)).ex fun x => (unif (Str b)).ex fun y => φ (Fin.append x y) := by
  rw [← ex_unif_equiv (Fin.appendEquiv a b), ex_unif_pair]
  rfl

end ConstantNoise
