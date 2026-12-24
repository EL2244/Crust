import Proofs.WitnessTests
/-! The kernel runs a chain of 13 blocks at the real parameters. -/
namespace PrimeDesign.KernelDemo
theorem nearRun : Cashed .real ∧ Replayed .real ∧ Rekeyed .real ∧ Sweepable .real ∧ Merged .real :=
  near_of histFile.k.eq (hostFile.k _) (testNear.k.eq ▸ (by decide +kernel : testNear.k .real idleFile (hostFile.k .real) = true))
theorem stoodReal : Stood .real 0 :=
  stood_of histFile.k.eq (hostFile.k _) (testStood.k.eq ▸ (by decide +kernel : testStood.k .real idleFile (hostFile.k .real) false 0 = true))
theorem stoodToy : Stood { Cfg.toy with X := true } 2 := stood_of histFile.k.eq (hostFile.k _)
  (testStood.k.eq ▸ (by decide +kernel : testStood.k { Cfg.toy with X := true } idleFile (hostFile.k { Cfg.toy with X := true }) true 2 = true))
end PrimeDesign.KernelDemo
