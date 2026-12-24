import Vrf.Symmetric.Secret.Witness.Bridges
import Vrf.Symmetric.Secret.Proof.DeltaBridge
/-! # The players of the bridges are the reductions for the frame -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Common Vrf.Core Vole
/-- At Ascon's permutation the players of the bridges have the chances of the reductions for the frame, run on the real tester or player. -/
def Reductions : Prop := EachProof fun X e he h₁ h₂ _ Γ' => ∀ (P : Type) rel (Γ : Nizk.System rel _ P _) J rc W once E,
  let F := frame X _ e he h₁ h₂; let C := keyedOn X _ e; let E' := beside E (.fixed (both Ascon.P)); let μ := unif Cipher.Dg
  (∀ A : Caller X e he h₁ h₂ Γ', C.listing E' (A.lister Γ J rc W once) = F.keyed.listing E (F.reduction Γ' Γ J rc W once (0 : Block) μ A.real)) ∧
  ∀ A : Judge X e he h₁ h₂ Γ', C.listing E' (A.listed Γ J rc W once) = F.keyed.listing E (F.listed Γ' Γ J rc once W (0 : Block) μ A.real) ∧
    ∀ ω η, C.telling E' ω η (A.told Γ J rc once) = F.keyed.telling E ω η (F.told' Γ' Γ J rc once (0 : Block) μ A.real)
theorem reductions : Reductions := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun A => at_ascon _ _ _ _ _ A _, fun A => ⟨listed_at _ _ _ _ _ A _, told_at _ _ _ _ A _⟩⟩
end Vrf.Symmetric.AsconVrf
