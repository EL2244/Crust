import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level5.Coarse.Weights
import ShannonKEM.DecryptionFailures.Certificates.Level5.Inner1.Weights
/-! The Taylor expansion of the distribution of the noise weight, evaluated for the keys of the
inner class with a total overlap from 4100 to 4400. -/
namespace ShannonKEM.Slots.Level5
set_option maxRecDepth 100000

theorem noise_checked_inner1_0 : Taylor.P.cert ⟨364544, 126, 428, 428, 4400, 94, 7, 219, 160, 29, 18⟩ 154 0 weights [⟨4100, 4400, 14, 40, 9, 3, weights_inner1⟩] = true := by decide +kernel

theorem noise_checked_inner1_1 : Taylor.P.cert ⟨364544, 126, 428, 428, 4400, 94, 7, 219, 160, 30, 47⟩ 154 0 weights [⟨4100, 4400, 14, 40, 9, 3, weights_inner1⟩] = true := by decide +kernel

end ShannonKEM.Slots.Level5
