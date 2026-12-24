import LedgerRules.TowerEndToEnd
import TowerProofs.ChildMcaCertificate
/-! Mutual correlated agreement (Mca) at the history proof's three levels is proved in mca_hcChild, so its extraction step needs no hypothesis about codes. -/
namespace CompiledCircuits.Cfg
open TowerProofs.SliceQuantum TowerProofs.ByteImages
theorem mca : Mca := TowerProofs.HiddenFolds.mca_hcChild
theorem stepC_free {σ τ ρ : Type} {c : Cfg} {m d μ g} {a : ListProofImage.Ad σ} {f} {aL : ℕ → AdL τ ρ} {row pin} (Ln) (o : c.imageBase m d μ g a f aL row pin = true) : ∃ n h, ∀ Q : ℕ, Q ≤ 2 ^ 131 →
    TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ StepCTop (c := c) m d Ln n h ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256)) :=
  have ⟨n, h, z⟩ := imageBase_end Ln o; ⟨n, h, z.2 mca⟩
#print axioms mca
#print axioms stepC_free
end CompiledCircuits.Cfg
