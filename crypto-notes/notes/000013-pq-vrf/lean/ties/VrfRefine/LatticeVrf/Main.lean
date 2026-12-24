import VrfRefine.LatticeVrf.Proof.Games
import VrfRefine.LatticeVrf.Proof.Shake
import VrfRefine.LatticeVrf.Proof.Plain
/-! # The theorems on the crate lattice-vrf -/
namespace VrfRefine.LatticeVrf.Main
theorem parsesKeys : ParsesKeys := parses_keys
theorem parsesProofs : ParsesProofs := parses_proofs
theorem verifies : Verifies := verifies_model
theorem refuses : Refuses := LatticeVrf.refuses
theorem generates : Generates := LatticeVrf.generates
theorem evaluates : Evaluates := evaluates_model
theorem proves : Proves := ⟨rule, rule_precise, proves_by⟩
theorem handsOver : HandsOver := LatticeVrf.handsOver
theorem correct : CodeCorrect := codeCorrect
theorem plain : Plain := LatticeVrf.plain
theorem joins : Joins := LatticeVrf.joins
theorem separates : Separates := LatticeVrf.separates
theorem reached : Reached := LatticeVrf.reached
theorem returns : Returns := LatticeVrf.returns
theorem carries : Carries := LatticeVrf.carries
theorem unique : CodeUnique := codeUnique
theorem honest : CodeHonest := codeHonest
theorem unbiased : CodeUnbiased := codeUnbiased
theorem complete : CodeComplete := codeComplete
theorem secret : CodeSecret := codeSecret
theorem anySeed : CodeAnySeed := codeAnySeed
theorem many : CodeMany := codeMany
end VrfRefine.LatticeVrf.Main
