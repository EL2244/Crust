import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.FromCertificates
import ShannonKEM.DecryptionFailures.RandomCoding.FourEvents
import ShannonKEM.DecryptionFailures.OneBlock.FromCertificates
import ShannonKEM.DecryptionFailures.NotNearest.FromCertificates
import ShannonKEM.DecryptionFailures.NotCovered.FromCertificates
import ShannonKEM.DecryptionFailures.Certificates.Level1.KeyClasses
import ShannonKEM.DecryptionFailures.Certificates.Level1.Coarse.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level1.Inner0.Noise
import ShannonKEM.DecryptionFailures.Certificates.Level1.Inner0.Events
/-! The bounds on the noise weight and on the failure of each polynomial, for the keys of the inner
class with a total overlap from 0 to 1780. -/
namespace ShannonKEM.Slots.Level1
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

attribute [local irreducible] Taylor.P.cert

theorem noise_inner0 : NoiseWeightBound (63744 + 63744) 84 248 248 innerKeys 0 1780 64 (pts 0 weights_inner0) := Taylor.whole noise (Taylor.next noise_checked_inner0_0 (.head _) (by decide) (Y := []) nofun) (by decide +kernel)

open ReedSolomon InnerBlock
attribute [local irreducible] lines linesE diag InnerBlock.cert1E InnerBlock.cert3E InnerBlock.cert4 partE cert2E

theorem first_polynomial_inner0 : LevelBound firstLevel 6 8 84 16 64 (pts 0 weights_inner0) 13 (10938246 / 2 ^ 164 + 861127 / 2 ^ 155) := ⟨11, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneU (feeds 6 8 8 16 84 64 weights_inner0 ⟨226, 112, 137, 203⟩ ⟨576, 30, 52, 0, 0, 0, 0⟩) first_block_checked_inner0) m ((by decide : ∀ m ∈ [5, 4, 4, 4, 4, 4], m ∈ [4, 5]) m q)) first_cover_sum_inner0 first_cover_checked_inner0, threeE nearCounts_checked (feeds 6 8 8 16 84 64 weights_inner0 ⟨399, 255, 140, 203⟩ ⟨576, 56, 143, 0, 0, 0, 0⟩) first_nearest_checked_inner0⟩

theorem second_polynomial_inner0 : LevelBound secondLevel 6 8 84 0 64 (pts 0 weights_inner0) 13 (12046358 / 2 ^ 159 + 647957 / 2 ^ 159) := ⟨5, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneL (L := secondLevel) (o := ⟨576, 42, 78, 32, 54, 165, 221⟩) second_block_checked_inner0) m ((by decide : ∀ m ∈ [7, 0, 2, 2, 3, 4, 7, 7], m ∈ [0, 2, 3, 4, 7]) m q)) second_cover_sum_inner0 second_cover_checked_inner0, (InnerBlock.four (v := ⟨301, 0, 619, 260, 520⟩) (S := 888) (diagonal 6 8 16 84 64 weights_inner0 994 1024 576) rfl second_nearest_checked_inner0).more⟩

end ShannonKEM.Slots.Level1
