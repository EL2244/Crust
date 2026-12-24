import Proofs.MetArchiveKernel
import HostPrograms.BuilderHost
/-! The kernel runs the test. -/
namespace PrimeDesign
kclone hostBuilder
theorem metBuilder : Met .toy histBuilder := KernelDemo.met_k histBuilder.k.eq (hostBuilder.k _) (by decide +kernel)
end PrimeDesign
#print axioms PrimeDesign.metBuilder
