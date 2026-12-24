import Mathlib
import Foundations.Circuit.Boolean

/-! Indicator functions for the values taken by affine maps. -/

noncomputable section

namespace Pke

/-- Every indicator tests whether an affine map equals a given value. -/
theorem hasCirc_indicators {α κ V : Type} [Bits α] [Fintype κ] [Fintype V] [Bits V] [Faithful V] [DecidableEq V]
    {val : κ → α → V} (h : ∀ k, IsAffine (val k)) :
    HasCirc (fun x (u : κ × V) => if val u.1 x = u.2 then (1 : F2) else 0)
      (Fintype.card (κ × V) * (len V * (len α + 2))) :=
  HasCirc.pi_const fun u => ((hasCirc_eq_const u.2).comp (h u.1).hasCirc).mono (le_of_eq (by ring))

end Pke
