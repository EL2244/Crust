import Vrf.Math.Rounds.Witness.Pins
/-! # Lucky answers of random oracles: the theorems -/
namespace Vrf.Rounds
theorem claim : Claim := ⟨lucky, single, systems lucky, fresh, chained, grinding⟩
theorem witnesses : Wit.Met ∧ Wit.Needs ∧ Wit.Chains ∧ Wit.Proofs ∧ Wit.Pins :=
  ⟨Wit.met, Wit.needs, Wit.chains, Wit.proofs, Wit.pins⟩
theorem stays : Wit.Stays := Wit.stays
theorem premises : Wit.Premises := Wit.premises
theorem logged : Wit.Logged := Wit.logged
theorem walks : Wit.Walks := Wit.walks
end Vrf.Rounds
