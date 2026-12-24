import Proofs.NearKernel
/-! The kernel runs a chain of three epochs, 12,288 blocks, at the real parameters. -/
namespace PrimeDesign
theorem KernelDemo.farRun : Met .real histFile ∧ Dormant .real := KernelDemo.far_of histFile.k.eq KernelDemo.idle_file (hostFile.k _)
  (KernelDemo.testFar.k.eq ▸ (by decide +kernel : KernelDemo.testFar.k .real KernelDemo.idleFile (hostFile.k .real) = true))
open KernelDemo in
theorem witnessed : Witnessed := ⟨farRun.1, nearRun.1, nearRun.2.1, stoodReal, stoodToy, nearRun.2.2.1, nearRun.2.2.2.1, farRun.2, nearRun.2.2.2.2, asked⟩
end PrimeDesign
