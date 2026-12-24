import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.FromCertificates
import ShannonKEM.DecryptionFailures.Certificates.Level5.Coarse.Weights
import ShannonKEM.DecryptionFailures.Certificates.Level5.Coarse.Noise
/-! The coarse bound on the noise weight holds for every key that passes the overlap test. -/
namespace ShannonKEM.Slots.Level5
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000

attribute [local irreducible] NoiseLaw.Packed.span

theorem noise : CoarseNoiseBound (182272 + 182272) 126 428 428 ⟨6252, 0, 252, 59⟩ 64 (pts 0 weights) := fewer (more noise_checked_7 (by decide) (more noise_checked_6 (by decide) (more noise_checked_5 (by decide) (more noise_checked_4 (by decide) (more noise_checked_3 (by decide) (more noise_checked_2 (by decide) (more noise_checked_1 (by decide) (more noise_checked_0 (by decide) (nothing))))))))) (by decide +kernel)

end ShannonKEM.Slots.Level5
