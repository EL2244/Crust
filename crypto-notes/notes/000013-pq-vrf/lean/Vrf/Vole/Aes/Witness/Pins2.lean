import Vrf.Vole.Aes.Statement.Count
/-! # The two risks, written out -/
noncomputable section
namespace Vrf.Vole.Aes
open Classical Common Equiv Cipher

/-- Each risk is the share of ciphers under which some first message has more than W points. -/
theorem risk_pin (G : Gadget) (Tail Pad : Type) {Com : Type} [Fintype Tail] [Fintype Pad] [Fintype Com] [Inhabited Com] (dm ln : ℕ) (R cut) (W : ℝ) :
    let bad E := ¬ Few (Com := Com) G Tail Pad dm ln R cut E W
    risk G Tail Pad dm ln R cut W = Core.mass (unif _) {E | bad E} ∧ ∀ (Salt : Type) [Fintype Salt] (e : Slot G ↪ Blk) (σ : Salt),
      riskDerived G Tail Pad dm ln R cut e σ W =
        Core.mass (unif ((Blk → Perm Blk) × (Salt → Perm Blk))) {ω | bad fun k => ω.1 (ω.2 σ (e k))} :=
  ⟨by rw [risk], fun _ _ _ _ => by rw [riskDerived]⟩
end Vrf.Vole.Aes
