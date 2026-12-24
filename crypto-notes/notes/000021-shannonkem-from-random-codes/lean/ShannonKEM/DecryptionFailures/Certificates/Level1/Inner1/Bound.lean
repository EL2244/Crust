import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.FromCertificates
import ShannonKEM.DecryptionFailures.RandomCoding.FourEvents
import ShannonKEM.DecryptionFailures.OneBlock.FromCertificates
import ShannonKEM.DecryptionFailures.NotNearest.FromCertificates
import ShannonKEM.DecryptionFailures.NotCovered.FromCertificates
import ShannonKEM.DecryptionFailures.Certificates.Level1.KeyClasses
import ShannonKEM.DecryptionFailures.Certificates.Level1.Coarse.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level1.Inner1.Noise
import ShannonKEM.DecryptionFailures.Certificates.Level1.Inner1.Events
/-! The bounds on the noise weight and on the failure of each polynomial, for the keys of the inner
class with a total overlap from 1780 to 1962. -/
namespace ShannonKEM.Slots.Level1
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

attribute [local irreducible] Taylor.P.cert

theorem noise_inner1 : NoiseWeightBound (63744 + 63744) 84 248 248 innerKeys 1780 1962 64 (pts 0 weights_inner1) := Taylor.whole noise (Taylor.next noise_checked_inner1_0 (.head _) (by decide) (Y := []) nofun) (by decide +kernel)

open ReedSolomon InnerBlock
attribute [local irreducible] lines linesE diag InnerBlock.cert1E InnerBlock.cert3E InnerBlock.cert4 partE cert2E

theorem first_polynomial_inner1 : LevelBound firstLevel 6 8 84 16 64 (pts 0 weights_inner1) 13 (13178071 / 2 ^ 164 + 804707 / 2 ^ 155) := ⟨11, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneU (feeds 6 8 8 16 84 64 weights_inner1 ⟨226, 112, 137, 203⟩ ⟨576, 30, 52, 0, 0, 0, 0⟩) first_block_checked_inner1) m ((by decide : ∀ m ∈ [5, 5, 5, 5, 5, 5], m ∈ [5]) m q)) first_cover_sum_inner1 first_cover_checked_inner1, threeE nearCounts_checked (feeds 6 8 8 16 84 64 weights_inner1 ⟨399, 255, 140, 203⟩ ⟨576, 56, 143, 0, 0, 0, 0⟩) first_nearest_checked_inner1⟩

theorem second_polynomial_inner1 : LevelBound secondLevel 6 8 84 0 64 (pts 0 weights_inner1) 13 (13019102 / 2 ^ 159 + 697598 / 2 ^ 159) := ⟨5, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneL (L := secondLevel) (o := ⟨576, 42, 78, 32, 54, 165, 221⟩) second_block_checked_inner1) m ((by decide : ∀ m ∈ [7, 0, 2, 2, 3, 4, 7, 7], m ∈ [0, 2, 3, 4, 7]) m q)) second_cover_sum_inner1 second_cover_checked_inner1, (InnerBlock.four (v := ⟨301, 0, 627, 260, 520⟩) (S := 888) (diagonal 6 8 16 84 64 weights_inner1 994 1024 576) rfl second_nearest_checked_inner1).more⟩

end ShannonKEM.Slots.Level1
