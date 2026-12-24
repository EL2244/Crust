import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.FromCertificates
import ShannonKEM.DecryptionFailures.RandomCoding.FourEvents
import ShannonKEM.DecryptionFailures.OneBlock.FromCertificates
import ShannonKEM.DecryptionFailures.NotNearest.FromCertificates
import ShannonKEM.DecryptionFailures.NotCovered.FromCertificates
import ShannonKEM.DecryptionFailures.Certificates.Level3.KeyClasses
import ShannonKEM.DecryptionFailures.Certificates.Level3.Coarse.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level3.Inner1.Noise
import ShannonKEM.DecryptionFailures.Certificates.Level3.Inner1.Events
/-! The bounds on the noise weight and on the failure of each polynomial, for the keys of the inner
class with a total overlap from 3330 to 3560. -/
namespace ShannonKEM.Slots.Level3
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

attribute [local irreducible] Taylor.P.cert

theorem noise_inner1 : NoiseWeightBound (108288 + 108288) 112 332 332 innerKeys 3330 3560 64 (pts 0 weights_inner1) := Taylor.whole noise (Taylor.next noise_checked_inner1_0 (.head _) (by decide) (Y := []) nofun) (by decide +kernel)

open ReedSolomon InnerBlock
attribute [local irreducible] lines linesE diag InnerBlock.cert1E InnerBlock.cert3E InnerBlock.cert4 partE cert2E

theorem first_polynomial_inner1 : LevelBound firstLevel 6 8 112 16 64 (pts 0 weights_inner1) 17 (15096392 / 2 ^ 230 + 948051 / 2 ^ 229) := ⟨13, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneU (feeds 6 8 8 16 112 64 weights_inner1 ⟨244, 130, 192, 279⟩ ⟨744, 32, 66, 0, 0, 0, 0⟩) first_block_checked_inner1) m ((by decide : ∀ m ∈ [5, 3, 3, 3, 3, 5], m ∈ [3, 5]) m q)) first_cover_sum_inner1 first_cover_checked_inner1, threeE nearCounts_checked (feeds 6 8 8 16 112 64 weights_inner1 ⟨550, 317, 196, 279⟩ ⟨744, 56, 205, 0, 0, 0, 0⟩) first_nearest_checked_inner1⟩

theorem second_polynomial_inner1 : LevelBound secondLevel 6 8 112 0 64 (pts 0 weights_inner1) 17 (14891206 / 2 ^ 229 + 898693 / 2 ^ 218) := ⟨6, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneL (L := secondLevel) (o := ⟨744, 36, 90, 26, 44, 239, 299⟩) second_block_checked_inner1) m ((by decide : ∀ m ∈ [7, 0, 3, 3, 3, 7, 7, 7], m ∈ [0, 3, 7]) m q)) second_cover_sum_inner1 second_cover_checked_inner1, (InnerBlock.four (v := ⟨411, 0, 825, 440, 860⟩) (S := 1056) (diagonal 6 8 16 112 64 weights_inner1 1162 1532 744) rfl second_nearest_checked_inner1).more⟩

end ShannonKEM.Slots.Level3
