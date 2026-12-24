import Vrf.Symmetric.Many.Witness.Bridges
import Vrf.Symmetric.Many.Proof.DeltaBridge
import Vrf.Symmetric.ManyIdeal.Main
/-! # Pseudorandomness for many users, against classical queries (designs/d-symmetric/proofs.md, sections 9 and 11) -/
namespace Vrf.Symmetric.Many.Main
theorem outer : Outer := Many.outer
theorem simulated : Simulated := Many.simulated
theorem renamed : Renamed := Many.renamed
theorem hidden : Hidden := Many.hidden
theorem reductionCounts : ReductionCounts := Many.reductionCounts
theorem crateSecret : CrateSecret := Many.crateSecret ManyIdeal.Main.flawed
theorem crateFigure : CrateFigure := Many.crateFigure ManyIdeal.Main.flawed
theorem hashedSecret : HashedSecret := Many.hashedSecret ManyIdeal.Main.flawed
theorem hashedFigure : HashedFigure := Many.hashedFigure ManyIdeal.Main.flawed
theorem crateBridge : CrateBridge := Many.crateBridge ManyIdeal.Main.flawed ManyIdeal.Main.atAscon ManyIdeal.Main.asconListing128
theorem hashedBridge : HashedBridge := Many.hashedBridge ManyIdeal.Main.flawed ManyIdeal.Main.atAscon ManyIdeal.Main.asconListing128
theorem simulable : Simulable := Many.simulable
theorem deltaCounts : DeltaCounts := Many.deltaCounts
theorem deltaHashes : DeltaHashes := Many.deltaHashes
theorem crateDelta : CrateDelta :=
  Many.crateDelta ManyIdeal.Main.flawed ManyIdeal.Main.atAscon ManyIdeal.Main.asconListing128 Sharp.asconTellingAny
theorem hashedDelta : HashedDelta :=
  Many.hashedDelta ManyIdeal.Main.flawed ManyIdeal.Main.atAscon ManyIdeal.Main.asconListing128 Sharp.asconTellingAny
theorem hashedBridgesAt : HashedBridgesAt := Many.hashedBridgesAt hashedBridge hashedDelta
theorem twins : Twins := Many.twins
theorem pins : Pins := Many.pins
theorem meets : Meets := Many.meets
theorem spent : Spent := Many.spent
theorem reals : Reals := Many.reals
end Vrf.Symmetric.Many.Main
