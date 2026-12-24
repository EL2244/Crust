import Proofs.BrokenTests
/-! The kernel runs the attacks on the steps. -/
namespace PrimeDesign.KernelDemo
open Broken
kclone noBalance
attack aBalance noBalance [histFile, histFile.k, step, noBalance]
theorem noBalance_loses : Loses histFile (steps @noBalance) .inflates := loses_of histFile.k.eq (M' := steps.k @noBalance.k) (by rw [steps.k.eq, noBalance.k.eq]) aBalance.noBalance
  (by decide +kernel)
kclone noRange
attack aRange noRange [histFile, histFile.k, step, noRange, MAX, big]
theorem noRange_loses : Loses histFile (steps @noRange) .inflates := loses_of histFile.k.eq (M' := steps.k @noRange.k) (by rw [steps.k.eq, noRange.k.eq]) aRange.noRange
  (by decide +kernel)
kclone noBind
attack aOld noBind [histFile, histFile.k, step, noBind, clearOne, clearOther]
theorem noBind_loses : Loses histFile (steps @noBind) .twice := loses_of histFile.k.eq (M' := steps.k @noBind.k) (by rw [steps.k.eq, noBind.k.eq]) aOld.noBind
  (by decide +kernel)
kclone noMeet
attack aMeet noMeet [histFile, histFile.k, step, noMeet, aged, agedSkip]
theorem noMeet_loses : Loses histFile (steps @noMeet) .twice := loses_of histFile.k.eq (M' := steps.k @noMeet.k) (by rw [steps.k.eq, noMeet.k.eq]) aMeet.noMeet
  (by decide +kernel)
kclone noSig
attack aSig noSig [histFile, histFile.k, step, noSig]
theorem noSig_loses : Loses histFile (steps @noSig) .steals := loses_of histFile.k.eq (M' := steps.k @noSig.k) (by rw [steps.k.eq, noSig.k.eq]) aSig.noSig
  (by decide +kernel)
kclone noQuorum
attack aQuorum noQuorum [histFile, histFile.k, step, noQuorum, auths, authsFew]
theorem noQuorum_loses : Loses histFile (steps @noQuorum) .steals := loses_of histFile.k.eq (M' := steps.k @noQuorum.k) (by rw [steps.k.eq, noQuorum.k.eq]) aQuorum.noQuorum
  (by decide +kernel)
kclone noOrder
attack aOrder noOrder [histFile, histFile.k, step, noOrder]
theorem noOrder_loses : Loses histFile (steps @noOrder) .steals := loses_of histFile.k.eq (M' := steps.k @noOrder.k) (by rw [steps.k.eq, noOrder.k.eq]) aOrder.noOrder
  (by decide +kernel)
kclone noKey
attack aKey noKey [histFile, histFile.k, step, noKey, secret, secretAlice, Group.fix, fixFee, Group.link, linkAny]
theorem noKey_loses : Loses histFile (steps @noKey) .steals := loses_of histFile.k.eq (M' := steps.k @noKey.k) (by rw [steps.k.eq, noKey.k.eq]) aKey.noKey
  (by decide +kernel)
kclone noCap
attack aCap noCap [histFile, histFile.k, step, noCap]
theorem noCap_loses : Loses histFile (steps @noCap) .overcharges := loses_of histFile.k.eq (M' := steps.k @noCap.k) (by rw [steps.k.eq, noCap.k.eq]) aCap.noCap
  (by decide +kernel)
kclone noDate
attack aDate noDate [histFile, histFile.k, step, noDate]
theorem noDate_loses : Loses histFile (steps @noDate) .late := loses_of histFile.k.eq (M' := steps.k @noDate.k) (by rw [steps.k.eq, noDate.k.eq]) aDate.noDate
  (by decide +kernel)
end PrimeDesign.KernelDemo
