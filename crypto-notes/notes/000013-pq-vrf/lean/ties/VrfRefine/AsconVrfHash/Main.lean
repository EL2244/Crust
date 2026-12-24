import VrfRefine.AsconVrfHash.Proof.Joins
/-! # The oracles of the crate ascon-vrf: top theorems -/
namespace VrfRefine.AsconVrfHash
theorem digests_refine : Digests := digests
theorem hashes_separate : Separates := separates
theorem ciphers_refine : Ciphers := ciphers
theorem oracles_join : Joins := joins
end VrfRefine.AsconVrfHash
