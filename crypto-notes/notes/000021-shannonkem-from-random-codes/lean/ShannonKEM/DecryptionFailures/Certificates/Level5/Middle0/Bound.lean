import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.FromCertificates
import ShannonKEM.DecryptionFailures.RandomCoding.FourEvents
import ShannonKEM.DecryptionFailures.OneBlock.FromCertificates
import ShannonKEM.DecryptionFailures.NotNearest.FromCertificates
import ShannonKEM.DecryptionFailures.NotCovered.FromCertificates
import ShannonKEM.DecryptionFailures.Certificates.Level5.KeyClasses
import ShannonKEM.DecryptionFailures.Certificates.Level5.Coarse.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level5.Middle0.Noise
import ShannonKEM.DecryptionFailures.Certificates.Level5.Middle0.Events
/-! The bounds on the noise weight and on the failure of each polynomial, for the keys of the middle
class with a total overlap from 0 to 4836. -/
namespace ShannonKEM.Slots.Level5
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

attribute [local irreducible] Taylor.P.cert

theorem noise_middle0 : NoiseWeightBound (182272 + 182272) 126 428 428 middleKeys 0 4836 64 (pts 0 weights_middle0) := Taylor.whole noise (Taylor.next noise_checked_middle0_1 (.head _) (by decide) (Taylor.next noise_checked_middle0_0 (.head _) (by decide) (Y := []) nofun)) (by decide +kernel)

open ReedSolomon InnerBlock
attribute [local irreducible] lines linesE diag InnerBlock.cert1E InnerBlock.cert3E InnerBlock.cert4 partE cert2E

theorem first_polynomial_middle0 : LevelBound firstLevel 6 8 126 16 64 (pts 0 weights_middle0) 20 (10204505 / 2 ^ 289 + 555030 / 2 ^ 282) := ⟨13, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneU (feeds 6 8 8 16 126 64 weights_middle0 ⟨262, 148, 220, 318⟩ ⟨828, 34, 80, 0, 0, 0, 0⟩) first_block_checked_middle0) m ((by decide : ∀ m ∈ [5, 1, 1, 2, 5, 5], m ∈ [1, 2, 5]) m q)) first_cover_sum_middle0 first_cover_checked_middle0, threeE nearCounts_checked (feeds 6 8 8 16 126 64 weights_middle0 ⟨730, 383, 220, 318⟩ ⟨828, 56, 271, 0, 0, 0, 0⟩) first_nearest_checked_middle0⟩

theorem second_polynomial_middle0 : LevelBound secondLevel 6 8 126 0 64 (pts 0 weights_middle0) 20 (13230995 / 2 ^ 289 + 889558 / 2 ^ 284) := ⟨7, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneL (L := secondLevel) (o := ⟨828, 40, 114, 30, 50, 269, 335⟩) second_block_checked_middle0) m ((by decide : ∀ m ∈ [6, 0, 2, 2, 6, 6, 6], m ∈ [0, 2, 6]) m q)) second_cover_sum_middle0 second_cover_checked_middle0, (InnerBlock.four (v := ⟨509, 0, 918, 560, 1120⟩) (S := 1140) (diagonal 6 8 16 126 64 weights_middle0 1246 1876 828) rfl second_nearest_checked_middle0).more⟩

end ShannonKEM.Slots.Level5
