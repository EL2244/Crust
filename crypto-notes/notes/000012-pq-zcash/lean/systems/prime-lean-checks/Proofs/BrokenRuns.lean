import Proofs.BrokenSteps
/-! The kernel runs the attacks on the validator, the history, the coin set and the device. -/
namespace PrimeDesign
namespace KernelDemo
open Broken
attack aWindow noWindow [histFile, histFile.k, block, noWindow]
theorem noWindow_loses : Loses histFile (blocks noWindow) .twice := loses_of histFile.k.eq (M' := blocks.k noWindow.k) (by rw [blocks.k.eq, noWindow.k.eq]) aWindow.noWindow
  (by decide +kernel)
attack aHalf halfWindow [histFile, histFile.k, block, halfWindow]
theorem halfWindow_loses : Loses histFile (blocks halfWindow) .twice := loses_of histFile.k.eq (M' := blocks.k halfWindow.k) (by rw [blocks.k.eq, halfWindow.k.eq]) aHalf.halfWindow
  (by decide +kernel)
attack aIds noIds [histFile, histFile.k, block, noIds]
theorem noIds_loses : Loses histFile (blocks noIds) .replays := loses_of histFile.k.eq (M' := blocks.k noIds.k) (by rw [blocks.k.eq, noIds.k.eq]) aIds.noIds
  (by decide +kernel)
attack aOld noGap [histFile, noGap.k, hostFile, gapHost]
theorem noGap_loses : Loses noGap rules .twice := loses_of noGap.k.eq rules.k.eq aOld.noGap
  (by decide +kernel)
attack aLift noLift [histFile, noLift.k, hostFile, liftHost]
theorem noLift_loses : Loses noLift rules .inflates := loses_of noLift.k.eq rules.k.eq aLift.noLift
  (by decide +kernel)
attack aOwn noOwn [histFile, histFile.k, Group.fix, fixFee, Group.link, linkAny]
theorem noOwn_loses : Loses histFile (presses noOwn) .diverts := loses_of histFile.k.eq (M' := presses.k noOwn) (by rw [presses.k.eq]) aOwn.noOwn
  (by decide +kernel)
attack aHeld noHeld [histFile, histFile.k]
theorem noHeld_mints : Mints noHeld := mints_of histFile.k.eq aHeld.noHeld (mints.k.eq ▸ (by decide +kernel : (go aHeld.noHeld).1.any (mints.k cx (histFile.k cx) noHeld) = true))
attack aAmount noAmount [histFile, histFile.k]
theorem noAmount_mints : Mints noAmount := mints_of histFile.k.eq aAmount.noAmount (mints.k.eq ▸ (by decide +kernel : (go aAmount.noAmount).1.any (mints.k cx (histFile.k cx) noAmount) = true))
attack aFee capOnly [histFile, histFile.k]
theorem capOnly_fools : Fools capOnly .fee := fools_of histFile.k.eq aFee.capOnly (fools.k.eq ▸ (by decide +kernel : (go aFee.capOnly).1.any (fools.k cx (histFile.k cx) capOnly .fee) = true))
attack aName payeeName [histFile, histFile.k]
theorem payeeName_fools : Fools payeeName .name := fools_of histFile.k.eq aName.payeeName (fools.k.eq ▸ (by decide +kernel : (go aName.payeeName).1.any (fools.k cx (histFile.k cx) payeeName .name) = true))
attack aLost unread [histFile, histFile.k, record, recordOther]
theorem unread_fools : Fools unread .lost := fools_of histFile.k.eq aLost.unread (fools.k.eq ▸ (by decide +kernel : (go aLost.unread).1.any (fools.k cx (histFile.k cx) unread .lost) = true))
end KernelDemo
open KernelDemo in
theorem fails : Fails := ⟨⟨fun _ => Iff.rfl, loses_not, noBalance_loses, noRange_loses, noLift_loses, noGap_loses, noBind_loses, noMeet_loses, noWindow_loses,
    halfWindow_loses, noIds_loses, noSig_loses, noQuorum_loses, noOrder_loses, noKey_loses, noCap_loses, noDate_loses, noOwn_loses⟩,
  ⟨not_mints, noHeld_mints, noAmount_mints⟩, Iff.rfl, fools_not, rfl, capOnly_fools, payeeName_fools, unread_fools⟩
end PrimeDesign
#print axioms PrimeDesign.fails
