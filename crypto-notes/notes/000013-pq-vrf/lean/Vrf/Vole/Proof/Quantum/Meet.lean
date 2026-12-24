import Vrf.Vole.Proof.Quantum.Ends
import Vrf.Select.Main
/-! # Two requests rarely share a salt -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk Fintype
/-- meet bounds a shared salt, and each request sets its flag with chance η at most. -/
def Meets : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) [Fintype (Pt R X)] {ζ : Ending X} (κ : Kit R X ζ) (G α : Type) (RG : G → Type)
  (side : Table RG) (wit : Kit.Wit0 R) (f : Tab X R → R.St → X.Salt → Kit.Note R X → PMF κ.Out')
  (p : Asker RG Pt.Ans R.St Unit (Proof κ.O) α) (j q d h n : ℕ) (η : ℝ), 0 ≤ η → Vole.Plays j q d h n p → (κ.sa matches .hashed → j ≤ 1) →
  (∀ g g', (∀ z, ¬ Kit.Pt.isSalt z → g z = g' z) → f g = f g') →
  (∀ g s σ r, (∀ y ∈ (f g s σ r).support, y.key = some σ ∧ ∀ z, Kit.Pt.isSalt z → y.writes z = none) ∧
    mean (f g s σ r) (fun y => ind y.flag) ≤ .ofReal η) →
  lost (play side κ.co.once (pi Pt.law) (κ.serving wit f) p) ≤ n * η + meet κ.sa κ.co n (Core.work q d (h + n + 1))
end Vrf.Vole
