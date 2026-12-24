import Vrf.Hash.Audit.Witness.Spared
/-! # Bias under the hashed salt, with free narrow trees: the theorems -/
namespace Vrf.Hash.Audit
theorem hashedBiasSpared : Salted.Spared ∧ Salted.SparedPage := ⟨Salted.spared, Salted.sparedPage⟩
theorem hashedBiasSparedControls : Salted.SparedWired ∧ Salted.OneTry ∧ Salted.OneSlot :=
  ⟨Salted.sparedWired, Salted.oneTry, Salted.oneSlot⟩
end Vrf.Hash.Audit
