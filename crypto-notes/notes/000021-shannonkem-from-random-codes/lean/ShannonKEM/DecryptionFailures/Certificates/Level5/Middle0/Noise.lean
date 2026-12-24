import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level5.Coarse.Weights
import ShannonKEM.DecryptionFailures.Certificates.Level5.Middle0.Weights
/-! The Taylor expansion of the distribution of the noise weight, evaluated for the keys of the
middle class with a total overlap from 0 to 4836. -/
namespace ShannonKEM.Slots.Level5
set_option maxRecDepth 100000

theorem noise_checked_middle0_0 : Taylor.P.cert ⟨364544, 126, 428, 428, 4836, 128, 15, 223, 164, 29, 18⟩ 158 0 weights [⟨0, 4836, 20, 48, 9, 3, weights_middle0⟩] = true := by decide +kernel

theorem noise_checked_middle0_1 : Taylor.P.cert ⟨364544, 126, 428, 428, 4836, 128, 15, 223, 164, 30, 47⟩ 158 0 weights [⟨0, 4836, 20, 48, 9, 3, weights_middle0⟩] = true := by decide +kernel

end ShannonKEM.Slots.Level5
