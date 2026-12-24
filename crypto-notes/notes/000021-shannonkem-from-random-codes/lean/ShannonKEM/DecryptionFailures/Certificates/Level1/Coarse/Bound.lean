import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.FromCertificates
import ShannonKEM.DecryptionFailures.Certificates.Level1.Coarse.Weights
import ShannonKEM.DecryptionFailures.Certificates.Level1.Coarse.Noise
/-! The coarse bound on the noise weight holds for every key that passes the overlap test. -/
namespace ShannonKEM.Slots.Level1
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000

attribute [local irreducible] NoiseLaw.Packed.span

theorem noise : CoarseNoiseBound (63744 + 63744) 84 248 248 ⟨2910, 0, 154, 39⟩ 64 (pts 0 weights) := fewer (more noise_checked_2 (by decide) (more noise_checked_1 (by decide) (more noise_checked_0 (by decide) (nothing)))) (by decide +kernel)

end ShannonKEM.Slots.Level1
