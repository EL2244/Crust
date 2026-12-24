import Vrf.Vole.Statement.QuantumIdeal
/-! # The game beside ideal tables, written out -/
noncomputable section
namespace Vrf.Vole.QWitness
open Classical Common Core

/-- The attacker wins exactly by an output that the verifier accepts and that is untrue. -/
theorem cheatsIdeal_pin {U Z Z' G α Y : Type} {V : Z → Type} {V' : Z' → Type} {RG : G → Type} (P : PublicCoin (Two V' V) α Y) (μ : PMF U) (t ν)
    (E : Env G RG) (p) : P.cheatsIdeal μ t ν E p = (beside (beside (table μ t) (.random ν)) E).Pr (do
      let x ← p; let ok ← left (P.verify x); pure (ok = true ∧ P.untrue x)) := rfl
end Vrf.Vole.QWitness
