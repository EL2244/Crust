import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level1.Coarse.Weights
import ShannonKEM.DecryptionFailures.Certificates.Level1.Passing2.Weights
/-! The Taylor expansion of the distribution of the noise weight, evaluated for the keys that pass
the overlap test with a total overlap from 2800 to 2910. -/
namespace ShannonKEM.Slots.Level1
set_option maxRecDepth 100000

theorem noise_checked_passing2_0 : Taylor.P.cert ⟨127488, 84, 248, 248, 2910, 154, 39, 187, 134, 47, 9⟩ 128 0 weights [⟨2800, 2910, 24, 54, 10, 3, weights_passing2⟩] = true := by decide +kernel

end ShannonKEM.Slots.Level1
