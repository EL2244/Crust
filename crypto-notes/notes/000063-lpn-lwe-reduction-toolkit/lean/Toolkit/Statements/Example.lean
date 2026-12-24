import Toolkit.Statements.StandardForms
import Toolkit.Statements.ErrorDistributions
/-! # Statement of the chain in the introduction -/
namespace Toolkit

/-- From LWE with Gaussian errors to a public key `(A, A S + E)` with bounded errors and eight short secrets. These are the
last two rows of the table in Section 1; the row before them is in `CheapSampler.Sized`. -/
def PublicKeyExample : Prop :=
  ∀ (B : Operations) [Arith B (ZMod (2 ^ 16))] (ψ : Law (ZMod (2 ^ 16))),
    let source := Plain _ 1024 2048 (ψ.iid _)
    let cut := inRing (ZMod (2 ^ 16)) (gaussian 13)
    let short := { Plain _ 1042 996 (cut.iid _) with secret := cut.iid _ }
    TrueGaussian ψ → (∀ p, Draws B (coin p) 1) → Inverts B (ZMod (2 ^ 16)) 64 → Draws B cut 64 →
    Reduces B source.adv short.adv (steps := 2 ^ 38) (bound := fun ε => 1.15 * ε + 2⁻¹ ^ 127) ∧
    Reduces B source.adv (vsUniform (short.manySecrets 8)).adv
      (programs := 8) (steps := 2 ^ 38) (bound := fun ε => 9.2 * ε + 2⁻¹ ^ 124)

end Toolkit
