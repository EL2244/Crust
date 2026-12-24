import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.FromCertificates
import ShannonKEM.DecryptionFailures.RandomCoding.FourEvents
import ShannonKEM.DecryptionFailures.OneBlock.FromCertificates
import ShannonKEM.DecryptionFailures.NotNearest.FromCertificates
import ShannonKEM.DecryptionFailures.NotCovered.FromCertificates
import ShannonKEM.DecryptionFailures.Certificates.Level5.KeyClasses
import ShannonKEM.DecryptionFailures.Certificates.Level5.Coarse.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level5.Passing0.Noise
import ShannonKEM.DecryptionFailures.Certificates.Level5.Passing0.Events
/-! The bounds on the noise weight and on the failure of each polynomial, for the keys that pass the
overlap test with a total overlap from 0 to 5680. -/
namespace ShannonKEM.Slots.Level5
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

attribute [local irreducible] Taylor.P.cert

theorem noise_passing0 : NoiseWeightBound (182272 + 182272) 126 428 428 passingKeys 0 5680 64 (pts 0 weights_passing0) := Taylor.whole noise (Taylor.next noise_checked_passing0_1 (.head _) (by decide) (Taylor.next noise_checked_passing0_0 (.head _) (by decide) (Y := []) nofun)) (by decide +kernel)

open ReedSolomon InnerBlock
attribute [local irreducible] lines linesE diag InnerBlock.cert1E InnerBlock.cert3E InnerBlock.cert4 partE cert2E

theorem first_polynomial_passing0 : LevelBound firstLevel 6 8 126 16 64 (pts 0 weights_passing0) 20 (10972205 / 2 ^ 283 + 798570 / 2 ^ 277) := ⟨13, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneU (feeds 6 8 8 16 126 64 weights_passing0 ⟨262, 148, 219, 318⟩ ⟨828, 34, 80, 0, 0, 0, 0⟩) first_block_checked_passing0) m ((by decide : ∀ m ∈ [5, 1, 1, 2, 5, 5], m ∈ [1, 2, 5]) m q)) first_cover_sum_passing0 first_cover_checked_passing0, threeE nearCounts_checked (feeds 6 8 8 16 126 64 weights_passing0 ⟨730, 383, 219, 318⟩ ⟨828, 56, 271, 0, 0, 0, 0⟩) first_nearest_checked_passing0⟩

theorem second_polynomial_passing0 : LevelBound secondLevel 6 8 126 0 64 (pts 0 weights_passing0) 20 (8850855 / 2 ^ 283 + 892260 / 2 ^ 280) := ⟨7, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneL (L := secondLevel) (o := ⟨828, 40, 114, 30, 50, 270, 335⟩) second_block_checked_passing0) m ((by decide : ∀ m ∈ [6, 0, 2, 2, 6, 6, 6], m ∈ [0, 2, 6]) m q)) second_cover_sum_passing0 second_cover_checked_passing0, (InnerBlock.four (v := ⟨509, 0, 915, 560, 1100⟩) (S := 1140) (diagonal 6 8 16 126 64 weights_passing0 1246 1856 828) rfl second_nearest_checked_passing0).more⟩

end ShannonKEM.Slots.Level5
