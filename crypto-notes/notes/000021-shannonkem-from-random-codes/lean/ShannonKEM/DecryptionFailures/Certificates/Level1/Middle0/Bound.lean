import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.FromCertificates
import ShannonKEM.DecryptionFailures.RandomCoding.FourEvents
import ShannonKEM.DecryptionFailures.OneBlock.FromCertificates
import ShannonKEM.DecryptionFailures.NotNearest.FromCertificates
import ShannonKEM.DecryptionFailures.NotCovered.FromCertificates
import ShannonKEM.DecryptionFailures.Certificates.Level1.KeyClasses
import ShannonKEM.DecryptionFailures.Certificates.Level1.Coarse.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level1.Middle0.Noise
import ShannonKEM.DecryptionFailures.Certificates.Level1.Middle0.Events
/-! The bounds on the noise weight and on the failure of each polynomial, for the keys of the middle
class with a total overlap from 0 to 2249. -/
namespace ShannonKEM.Slots.Level1
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

attribute [local irreducible] Taylor.P.cert

theorem noise_middle0 : NoiseWeightBound (63744 + 63744) 84 248 248 middleKeys 0 2249 64 (pts 0 weights_middle0) := Taylor.whole noise (Taylor.next noise_checked_middle0_0 (.head _) (by decide) (Y := []) nofun) (by decide +kernel)

open ReedSolomon InnerBlock
attribute [local irreducible] lines linesE diag InnerBlock.cert1E InnerBlock.cert3E InnerBlock.cert4 partE cert2E

theorem first_polynomial_middle0 : LevelBound firstLevel 6 8 84 16 64 (pts 0 weights_middle0) 13 (16226892 / 2 ^ 162 + 540377 / 2 ^ 152) := ⟨11, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneU (feeds 6 8 8 16 84 64 weights_middle0 ⟨228, 114, 134, 203⟩ ⟨576, 30, 54, 0, 0, 0, 0⟩) first_block_checked_middle0) m ((by decide : ∀ m ∈ [5, 5, 5, 5, 5, 5], m ∈ [5]) m q)) first_cover_sum_middle0 first_cover_checked_middle0, threeE nearCounts_checked (feeds 6 8 8 16 84 64 weights_middle0 ⟨399, 255, 140, 203⟩ ⟨576, 56, 143, 0, 0, 0, 0⟩) first_nearest_checked_middle0⟩

theorem second_polynomial_middle0 : LevelBound secondLevel 6 8 84 0 64 (pts 0 weights_middle0) 13 (15013585 / 2 ^ 157 + 927515 / 2 ^ 158) := ⟨5, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneL (L := secondLevel) (o := ⟨576, 42, 78, 32, 54, 166, 221⟩) second_block_checked_middle0) m ((by decide : ∀ m ∈ [7, 0, 2, 2, 3, 4, 7, 7], m ∈ [0, 2, 3, 4, 7]) m q)) second_cover_sum_middle0 second_cover_checked_middle0, (InnerBlock.four (v := ⟨301, 0, 617, 260, 520⟩) (S := 888) (diagonal 6 8 16 84 64 weights_middle0 994 1024 576) rfl second_nearest_checked_middle0).more⟩

end ShannonKEM.Slots.Level1
