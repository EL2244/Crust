import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.FromCertificates
import ShannonKEM.DecryptionFailures.RandomCoding.FourEvents
import ShannonKEM.DecryptionFailures.OneBlock.FromCertificates
import ShannonKEM.DecryptionFailures.NotNearest.FromCertificates
import ShannonKEM.DecryptionFailures.NotCovered.FromCertificates
import ShannonKEM.DecryptionFailures.Certificates.Level5.KeyClasses
import ShannonKEM.DecryptionFailures.Certificates.Level5.Coarse.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level5.Inner0.Noise
import ShannonKEM.DecryptionFailures.Certificates.Level5.Inner0.Events
/-! The bounds on the noise weight and on the failure of each polynomial, for the keys of the inner
class with a total overlap from 0 to 4100. -/
namespace ShannonKEM.Slots.Level5
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

attribute [local irreducible] Taylor.P.cert

theorem noise_inner0 : NoiseWeightBound (182272 + 182272) 126 428 428 innerKeys 0 4100 64 (pts 0 weights_inner0) := Taylor.whole noise (Taylor.next noise_checked_inner0_1 (.head _) (by decide) (Taylor.next noise_checked_inner0_0 (.head _) (by decide) (Y := []) nofun)) (by decide +kernel)

open ReedSolomon InnerBlock
attribute [local irreducible] lines linesE diag InnerBlock.cert1E InnerBlock.cert3E InnerBlock.cert4 partE cert2E

theorem first_polynomial_inner0 : LevelBound firstLevel 6 8 126 16 64 (pts 0 weights_inner0) 20 (9531308 / 2 ^ 292 + 1026438 / 2 ^ 285) := ⟨13, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneU (feeds 6 8 8 16 126 64 weights_inner0 ⟨270, 156, 216, 318⟩ ⟨828, 36, 84, 0, 0, 0, 0⟩) first_block_checked_inner0) m ((by decide : ∀ m ∈ [5, 1, 1, 2, 5, 5], m ∈ [1, 2, 5]) m q)) first_cover_sum_inner0 first_cover_checked_inner0, threeE nearCounts_checked (feeds 6 8 8 16 126 64 weights_inner0 ⟨730, 383, 220, 318⟩ ⟨828, 56, 271, 0, 0, 0, 0⟩) first_nearest_checked_inner0⟩

theorem second_polynomial_inner0 : LevelBound secondLevel 6 8 126 0 64 (pts 0 weights_inner0) 20 (15760054 / 2 ^ 293 + 678028 / 2 ^ 285) := ⟨7, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneL (L := secondLevel) (o := ⟨828, 42, 124, 32, 54, 266, 337⟩) second_block_checked_inner0) m ((by decide : ∀ m ∈ [6, 0, 2, 2, 6, 6, 6], m ∈ [0, 2, 6]) m q)) second_cover_sum_inner0 second_cover_checked_inner0, (InnerBlock.four (v := ⟨509, 0, 919, 560, 1120⟩) (S := 1140) (diagonal 6 8 16 126 64 weights_inner0 1246 1876 828) rfl second_nearest_checked_inner0).more⟩

end ShannonKEM.Slots.Level5
