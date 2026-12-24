import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level1.Coarse.Weights
import ShannonKEM.DecryptionFailures.Certificates.Level1.Passing1.Weights
/-! The Taylor expansion of the distribution of the noise weight, evaluated for the keys that pass
the overlap test with a total overlap from 2530 to 2800. -/
namespace ShannonKEM.Slots.Level1
set_option maxRecDepth 100000

theorem noise_checked_passing1_0 : Taylor.P.cert ⟨127488, 84, 248, 248, 2910, 154, 39, 187, 134, 47, 9⟩ 128 0 weights [⟨2530, 2800, 24, 54, 10, 3, weights_passing1⟩] = true := by decide +kernel

end ShannonKEM.Slots.Level1
