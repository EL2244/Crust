import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.FromCertificates
import ShannonKEM.DecryptionFailures.RandomCoding.FourEvents
import ShannonKEM.DecryptionFailures.OneBlock.FromCertificates
import ShannonKEM.DecryptionFailures.NotNearest.FromCertificates
import ShannonKEM.DecryptionFailures.NotCovered.FromCertificates
import ShannonKEM.DecryptionFailures.Certificates.Level3.KeyClasses
import ShannonKEM.DecryptionFailures.Certificates.Level3.Coarse.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level3.Middle1.Noise
import ShannonKEM.DecryptionFailures.Certificates.Level3.Middle1.Events
/-! The bounds on the noise weight and on the failure of each polynomial, for the keys of the middle
class with a total overlap from 3740 to 3985. -/
namespace ShannonKEM.Slots.Level3
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

attribute [local irreducible] Taylor.P.cert

theorem noise_middle1 : NoiseWeightBound (108288 + 108288) 112 332 332 middleKeys 3740 3985 64 (pts 0 weights_middle1) := Taylor.whole noise (Taylor.next noise_checked_middle1_1 (.head _) (by decide) (Taylor.next noise_checked_middle1_0 (.head _) (by decide) (Y := []) nofun)) (by decide +kernel)

open ReedSolomon InnerBlock
attribute [local irreducible] lines linesE diag InnerBlock.cert1E InnerBlock.cert3E InnerBlock.cert4 partE cert2E

theorem first_polynomial_middle1 : LevelBound firstLevel 6 8 112 16 64 (pts 0 weights_middle1) 17 (13159651 / 2 ^ 226 + 668882 / 2 ^ 228) := ⟨13, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneU (feeds 6 8 8 16 112 64 weights_middle1 ⟨244, 130, 192, 279⟩ ⟨744, 32, 66, 0, 0, 0, 0⟩) first_block_checked_middle1) m ((by decide : ∀ m ∈ [5, 5, 5, 5, 5, 5], m ∈ [5]) m q)) first_cover_sum_middle1 first_cover_checked_middle1, threeE nearCounts_checked (feeds 6 8 8 16 112 64 weights_middle1 ⟨550, 317, 196, 279⟩ ⟨744, 56, 205, 0, 0, 0, 0⟩) first_nearest_checked_middle1⟩

theorem second_polynomial_middle1 : LevelBound secondLevel 6 8 112 0 64 (pts 0 weights_middle1) 17 (8447364 / 2 ^ 227 + 940919 / 2 ^ 217) := ⟨6, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneL (L := secondLevel) (o := ⟨744, 36, 90, 26, 44, 240, 299⟩) second_block_checked_middle1) m ((by decide : ∀ m ∈ [7, 0, 3, 3, 3, 7, 7, 7], m ∈ [0, 3, 7]) m q)) second_cover_sum_middle1 second_cover_checked_middle1, (InnerBlock.four (v := ⟨411, 0, 824, 440, 860⟩) (S := 1056) (diagonal 6 8 16 112 64 weights_middle1 1162 1532 744) rfl second_nearest_checked_middle1).more⟩

end ShannonKEM.Slots.Level3
