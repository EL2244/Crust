import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level1.Coarse.Weights
import ShannonKEM.DecryptionFailures.Certificates.Level1.Middle0.Weights
/-! The Taylor expansion of the distribution of the noise weight, evaluated for the keys of the
middle class with a total overlap from 0 to 2249. -/
namespace ShannonKEM.Slots.Level1
set_option maxRecDepth 100000

theorem noise_checked_middle0_0 : Taylor.P.cert ⟨127488, 84, 248, 248, 2249, 93, 15, 175, 122, 49, 8⟩ 116 0 weights [⟨0, 2249, 20, 48, 9, 3, weights_middle0⟩] = true := by decide +kernel

end ShannonKEM.Slots.Level1
