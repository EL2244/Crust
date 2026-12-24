import Vrf.Nizk.Statement.Laws
/-! # Pins: what the laws give, written out -/
noncomputable section
namespace Vrf.Nizk.Witness
open Classical Common

/-- The laws hold the game hop. -/
def Gives : Prop := ∀ (G S W Z P D : Type) (RG : G → Type) (V : Z → Type) (rel : S → W → Prop) (E : Env (G ⊕ Z) (Two RG V)),
  Laws.Games → ∀ Γ : System rel V P D, Laws.OrderAt Γ E ∧ Laws.HopAt Γ E ∧ Laws.CountAt Γ E
theorem gives : Gives := fun G S W Z P D RG V rel E c Γ =>
  have h := (c G S W Z P D RG V rel Γ E).2.2; ⟨h.1, h.2.1, h.2.2.1⟩
end Vrf.Nizk.Witness
