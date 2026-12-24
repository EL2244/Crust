import Proofs.KernelSort
/-! The kernel runs the test. -/
namespace PrimeDesign
theorem metFile : Met .toy histFile := KernelDemo.met_k histFile.k.eq (hostFile.k _) (by decide +kernel)
end PrimeDesign
#print axioms PrimeDesign.metFile
