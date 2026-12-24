import Vrf.Math.Ideal.Calc
import Common.Tools.Law
/-! # Chances in a world as means over its tables -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal
open scoped ENNReal
variable {Q α : Type} {R : Q → Type}

theorem mean_fixed_map {β : Type} (g : (x : Q) → R x) (p : Prog Q R α) (f : α → β) (φ : β → ℝ≥0∞) :
    mean (fixed g (f <$> p)) φ = mean (fixed g p) fun a => φ (f a) := by
  rw [Law.map_eq, fixed_bind', mean_bind]; simp [fixed]
theorem pr_world (W : Ideal.World) (p : W.Ω → Prog W.Z W.R Prop) :
    W.Pr p = (mean W.μ fun ω => mean (fixed (W.g ω) (p ω)) ind).toReal := by
  rw [Ideal.World.Pr, ← mean_ind_true, mean_bind]

end Vrf.Ring
