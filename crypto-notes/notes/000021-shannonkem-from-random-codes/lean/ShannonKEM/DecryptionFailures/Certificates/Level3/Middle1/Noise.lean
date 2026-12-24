import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level3.Coarse.Weights
import ShannonKEM.DecryptionFailures.Certificates.Level3.Middle1.Weights
/-! The Taylor expansion of the distribution of the noise weight, evaluated for the keys of the
middle class with a total overlap from 3740 to 3985. -/
namespace ShannonKEM.Slots.Level3
set_option maxRecDepth 100000

theorem noise_checked_middle1_0 : Taylor.P.cert ⟨216576, 112, 332, 332, 3985, 116, 15, 215, 158, 28, 14⟩ 152 0 weights [⟨3740, 3985, 20, 48, 9, 3, weights_middle1⟩] = true := by decide +kernel

theorem noise_checked_middle1_1 : Taylor.P.cert ⟨216576, 112, 332, 332, 3985, 116, 15, 215, 158, 29, 42⟩ 152 0 weights [⟨3740, 3985, 20, 48, 9, 3, weights_middle1⟩] = true := by decide +kernel

end ShannonKEM.Slots.Level3
