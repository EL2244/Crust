import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.FromCertificates
import ShannonKEM.DecryptionFailures.RandomCoding.FourEvents
import ShannonKEM.DecryptionFailures.OneBlock.FromCertificates
import ShannonKEM.DecryptionFailures.NotNearest.FromCertificates
import ShannonKEM.DecryptionFailures.NotCovered.FromCertificates
import ShannonKEM.DecryptionFailures.Certificates.Level1.KeyClasses
import ShannonKEM.DecryptionFailures.Certificates.Level1.Coarse.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level1.Passing0.Noise
import ShannonKEM.DecryptionFailures.Certificates.Level1.Passing0.Events
/-! The bounds on the noise weight and on the failure of each polynomial, for the keys that pass the
overlap test with a total overlap from 0 to 2530. -/
namespace ShannonKEM.Slots.Level1
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

attribute [local irreducible] Taylor.P.cert

theorem noise_passing0 : NoiseWeightBound (63744 + 63744) 84 248 248 passingKeys 0 2530 64 (pts 0 weights_passing0) := Taylor.whole noise (Taylor.next noise_checked_passing0_0 (.head _) (by decide) (Y := []) nofun) (by decide +kernel)

open ReedSolomon InnerBlock
attribute [local irreducible] lines linesE diag InnerBlock.cert1E InnerBlock.cert3E InnerBlock.cert4 partE cert2E

theorem first_polynomial_passing0 : LevelBound firstLevel 6 8 84 16 64 (pts 0 weights_passing0) 13 (12705190 / 2 ^ 158 + 929640 / 2 ^ 149) := ⟨11, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneU (feeds 6 8 8 16 84 64 weights_passing0 ⟨228, 114, 133, 203⟩ ⟨576, 30, 54, 0, 0, 0, 0⟩) first_block_checked_passing0) m ((by decide : ∀ m ∈ [5, 4, 4, 4, 4, 4], m ∈ [4, 5]) m q)) first_cover_sum_passing0 first_cover_checked_passing0, threeE nearCounts_checked (feeds 6 8 8 16 84 64 weights_passing0 ⟨399, 255, 139, 203⟩ ⟨576, 56, 143, 0, 0, 0, 0⟩) first_nearest_checked_passing0⟩

theorem second_polynomial_passing0 : LevelBound secondLevel 6 8 84 0 64 (pts 0 weights_passing0) 13 (13995938 / 2 ^ 153 + 702005 / 2 ^ 155) := ⟨5, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneL (L := secondLevel) (o := ⟨576, 42, 78, 32, 54, 166, 221⟩) second_block_checked_passing0) m ((by decide : ∀ m ∈ [7, 0, 2, 2, 3, 4, 7, 7], m ∈ [0, 2, 3, 4, 7]) m q)) second_cover_sum_passing0 second_cover_checked_passing0, (InnerBlock.four (v := ⟨301, 0, 614, 260, 520⟩) (S := 888) (diagonal 6 8 16 84 64 weights_passing0 994 1024 576) rfl second_nearest_checked_passing0).more⟩

end ShannonKEM.Slots.Level1
