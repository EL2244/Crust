import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.FromCertificates
import ShannonKEM.DecryptionFailures.RandomCoding.FourEvents
import ShannonKEM.DecryptionFailures.OneBlock.FromCertificates
import ShannonKEM.DecryptionFailures.NotNearest.FromCertificates
import ShannonKEM.DecryptionFailures.NotCovered.FromCertificates
import ShannonKEM.DecryptionFailures.Certificates.Level3.KeyClasses
import ShannonKEM.DecryptionFailures.Certificates.Level3.Coarse.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level3.Passing0.Noise
import ShannonKEM.DecryptionFailures.Certificates.Level3.Passing0.Events
/-! The bounds on the noise weight and on the failure of each polynomial, for the keys that pass the
overlap test with a total overlap from 0 to 5106. -/
namespace ShannonKEM.Slots.Level3
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

attribute [local irreducible] Taylor.P.cert

theorem noise_passing0 : NoiseWeightBound (108288 + 108288) 112 332 332 passingKeys 0 5106 64 (pts 0 weights_passing0) := Taylor.whole noise (Taylor.next noise_checked_passing0_1 (.head _) (by decide) (Taylor.next noise_checked_passing0_0 (.head _) (by decide) (Y := []) nofun)) (by decide +kernel)

open ReedSolomon InnerBlock
attribute [local irreducible] lines linesE diag InnerBlock.cert1E InnerBlock.cert3E InnerBlock.cert4 partE cert2E

theorem first_polynomial_passing0 : LevelBound firstLevel 6 8 112 16 64 (pts 0 weights_passing0) 17 (9535638 / 2 ^ 221 + 552016 / 2 ^ 222) := ⟨13, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneU (feeds 6 8 8 16 112 64 weights_passing0 ⟨234, 120, 195, 279⟩ ⟨744, 30, 60, 0, 0, 0, 0⟩) first_block_checked_passing0) m ((by decide : ∀ m ∈ [5, 3, 3, 3, 3, 5], m ∈ [3, 5]) m q)) first_cover_sum_passing0 first_cover_checked_passing0, threeE nearCounts_checked (feeds 6 8 8 16 112 64 weights_passing0 ⟨550, 317, 195, 279⟩ ⟨744, 56, 205, 0, 0, 0, 0⟩) first_nearest_checked_passing0⟩

theorem second_polynomial_passing0 : LevelBound secondLevel 6 8 112 0 64 (pts 0 weights_passing0) 17 (15121361 / 2 ^ 220 + 721209 / 2 ^ 212) := ⟨6, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneL (L := secondLevel) (o := ⟨744, 36, 90, 26, 44, 241, 299⟩) second_block_checked_passing0) m ((by decide : ∀ m ∈ [7, 0, 3, 3, 3, 7, 7, 7], m ∈ [0, 3, 7]) m q)) second_cover_sum_passing0 second_cover_checked_passing0, (InnerBlock.four (v := ⟨411, 0, 810, 420, 840⟩) (S := 1056) (diagonal 6 8 16 112 64 weights_passing0 1162 1512 744) rfl second_nearest_checked_passing0).more⟩

end ShannonKEM.Slots.Level3
