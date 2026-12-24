import VrfRefine.AsconRingHash.Proof.Cuts
/-! # The module oracle of ascon-ring-vrf: top theorems -/
namespace VrfRefine.AsconRingHash
theorem hashes_join : Joins := joins
theorem tables_unfold : Unfolds := unfolds
theorem hashes_separate : Separates := separates
theorem calls_cut : Cuts := cuts
end VrfRefine.AsconRingHash
