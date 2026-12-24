import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level1.Coarse.Weights
import ShannonKEM.DecryptionFailures.Certificates.Level1.Inner1.Weights
/-! The Taylor expansion of the distribution of the noise weight, evaluated for the keys of the
inner class with a total overlap from 1780 to 1962. -/
namespace ShannonKEM.Slots.Level1
set_option maxRecDepth 100000

theorem noise_checked_inner1_0 : Taylor.P.cert ⟨127488, 84, 248, 248, 1962, 65, 7, 169, 116, 52, 7⟩ 110 0 weights [⟨1780, 1962, 15, 44, 9, 3, weights_inner1⟩] = true := by decide +kernel

end ShannonKEM.Slots.Level1
