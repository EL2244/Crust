import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level5.Coarse.Weights
import ShannonKEM.DecryptionFailures.Certificates.Level5.Passing0.Weights
/-! The Taylor expansion of the distribution of the noise weight, evaluated for the keys that pass
the overlap test with a total overlap from 0 to 5680. -/
namespace ShannonKEM.Slots.Level5
set_option maxRecDepth 100000

theorem noise_checked_passing0_0 : Taylor.P.cert ⟨364544, 126, 428, 428, 6252, 252, 59, 235, 176, 27, 20⟩ 168 0 weights [⟨0, 5680, 22, 52, 10, 3, weights_passing0⟩] = true := by decide +kernel

theorem noise_checked_passing0_1 : Taylor.P.cert ⟨364544, 126, 428, 428, 6252, 252, 59, 235, 176, 27, 47⟩ 168 0 weights [⟨0, 5680, 22, 52, 10, 3, weights_passing0⟩] = true := by decide +kernel

end ShannonKEM.Slots.Level5
