import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level3.Coarse.Weights
import ShannonKEM.DecryptionFailures.Certificates.Level3.Inner1.Weights
/-! The Taylor expansion of the distribution of the noise weight, evaluated for the keys of the
inner class with a total overlap from 3330 to 3560. -/
namespace ShannonKEM.Slots.Level3
set_option maxRecDepth 100000

theorem noise_checked_inner1_0 : Taylor.P.cert ⟨216576, 112, 332, 332, 3560, 84, 7, 211, 154, 58, 14⟩ 148 0 weights [⟨3330, 3560, 16, 44, 9, 3, weights_inner1⟩] = true := by decide +kernel

end ShannonKEM.Slots.Level3
