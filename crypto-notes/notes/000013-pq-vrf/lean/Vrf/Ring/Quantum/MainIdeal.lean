import Vrf.Ring.Quantum.Witness.Ideal
/-! # ε_tell and ε_twin for an ideal permutation -/
namespace Vrf.Ring
theorem idealTell : IdealTell := QIdeal.tell_le
theorem idealTellPage : IdealTellPage := QIdeal.tell_page
theorem idealTwin : IdealTwin := QIdeal.twin_le
theorem idealTwinPage : IdealTwinPage := QIdeal.twin_page
theorem idealBudgets : IdealBudgets := QIdeal.budgets
theorem mapsSized : MapsSized := QIdeal.mapsSized
theorem twinCovers : TwinCovers := QIdeal.covers
theorem idealWitness : IdealWitness.Claim := IdealWitness.claim
end Vrf.Ring
