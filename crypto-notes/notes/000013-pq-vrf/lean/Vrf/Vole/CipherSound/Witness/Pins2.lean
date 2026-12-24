import Vrf.Vole.Statement.CipherTwo
/-! # The game on named hashes at degree 2, written out -/
noncomputable section
namespace Vrf.Vole.Cipher.Witness
open Classical Common

/-- The attacker wins exactly by an output that the verifier accepts and that is false. -/
theorem cheatsTwo_pin {X G : Type} {RX : X → Type} {RG : G → Type} {P : Params} (A : Names P RX) {ε : ℝ} (D : P.R.Doom ε) (ρ) (E : Env G RG) (p) :
    A.cheatsTwo D ρ E p = (Core.beside (Core.beside (ideal P) (.random ρ)) E).Pr (do
      let y ← p; let ok ← Core.left (A.verifyTwo y); pure (ok = true ∧ D.False y.1 () ())) := rfl
end Vrf.Vole.Cipher.Witness
