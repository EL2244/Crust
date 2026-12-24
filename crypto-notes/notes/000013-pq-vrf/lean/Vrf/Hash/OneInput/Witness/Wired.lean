import Vrf.Hash.OneInput.Statement
/-! # Pin: what the claims cover -/
noncomputable section
namespace Vrf.Hash.OneInput.Witness
open Classical Common
/-- The claims cover each good shape, each number of owners and both settings of corruption. -/
def Covers : Prop :=
  (∀ P : ∀ {Msg X : Type} [Fintype Msg] [Fintype X] (s : Shape Msg), (s.Pt ↪ X) → Prop, Each P ↔
    ∀ (Msg X : Type) [Fintype Msg] [Fintype X] (s : Shape Msg) (e : s.Pt ↪ X), s.Ok → P s e) ∧
  ∀ P : ∀ {Msg X : Type} [Fintype Msg] [Fintype X] (s : Shape Msg) (_ : s.Pt ↪ X) (n : ℕ), PMF (Fin n → Half) → Bool → Prop, Owners P ↔
    ∀ (Msg X : Type) [Fintype Msg] [Fintype X] (s : Shape Msg) (e : s.Pt ↪ X), s.Ok → s.counter → ∀ n χ corrupt, P s e n χ corrupt
theorem wired : Covers := ⟨fun _ => .rfl, fun _ => .rfl⟩
end Vrf.Hash.OneInput.Witness
