import Vrf.Hash.Delay.Statement
/-! # Pin: what the claims cover -/
noncomputable section
namespace Vrf.Hash.Delay.Witness
open Classical
/-- The claims cover each family that meets the premises. -/
def Covers : Prop := ∀ P : ∀ {X ι κ Y : Type} [Fintype ι] [Fintype Y] [Nonempty Y], Family X ι κ Y → ℝ → ℝ → Prop, Each P ↔
  ∀ (X ι κ Y : Type) [Fintype ι] [Fintype Y] [Nonempty Y] (F : Family X ι κ Y) ε δ, F.Ok ε δ → P F ε δ
theorem wired : Covers := fun _ => .rfl
end Vrf.Hash.Delay.Witness
