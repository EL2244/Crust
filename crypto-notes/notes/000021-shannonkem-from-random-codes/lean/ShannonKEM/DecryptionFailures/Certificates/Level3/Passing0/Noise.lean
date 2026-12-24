import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level3.Coarse.Weights
import ShannonKEM.DecryptionFailures.Certificates.Level3.Passing0.Weights
/-! The Taylor expansion of the distribution of the noise weight, evaluated for the keys that pass
the overlap test with a total overlap from 0 to 5106. -/
namespace ShannonKEM.Slots.Level3
set_option maxRecDepth 100000

theorem noise_checked_passing0_0 : Taylor.P.cert ⟨216576, 112, 332, 332, 5106, 211, 49, 229, 172, 27, 15⟩ 166 0 weights [⟨0, 5106, 24, 54, 10, 3, weights_passing0⟩] = true := by decide +kernel

theorem noise_checked_passing0_1 : Taylor.P.cert ⟨216576, 112, 332, 332, 5106, 211, 49, 229, 172, 28, 42⟩ 166 0 weights [⟨0, 5106, 24, 54, 10, 3, weights_passing0⟩] = true := by decide +kernel

end ShannonKEM.Slots.Level3
