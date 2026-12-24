import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.FromCertificates
import ShannonKEM.DecryptionFailures.RandomCoding.FourEvents
import ShannonKEM.DecryptionFailures.OneBlock.FromCertificates
import ShannonKEM.DecryptionFailures.NotNearest.FromCertificates
import ShannonKEM.DecryptionFailures.NotCovered.FromCertificates
import ShannonKEM.DecryptionFailures.Certificates.Level1.KeyClasses
import ShannonKEM.DecryptionFailures.Certificates.Level1.Coarse.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level1.Passing1.Noise
import ShannonKEM.DecryptionFailures.Certificates.Level1.Passing1.Events
/-! The bounds on the noise weight and on the failure of each polynomial, for the keys that pass the
overlap test with a total overlap from 2530 to 2800. -/
namespace ShannonKEM.Slots.Level1
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

attribute [local irreducible] Taylor.P.cert

theorem noise_passing1 : NoiseWeightBound (63744 + 63744) 84 248 248 passingKeys 2530 2800 64 (pts 0 weights_passing1) := Taylor.whole noise (Taylor.next noise_checked_passing1_0 (.head _) (by decide) (Y := []) nofun) (by decide +kernel)

open ReedSolomon InnerBlock
attribute [local irreducible] lines linesE diag InnerBlock.cert1E InnerBlock.cert3E InnerBlock.cert4 partE cert2E

theorem first_polynomial_passing1 : LevelBound firstLevel 6 8 84 16 64 (pts 0 weights_passing1) 13 (11720553 / 2 ^ 158 + 883663 / 2 ^ 149) := ⟨11, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneU (feeds 6 8 8 16 84 64 weights_passing1 ⟨228, 114, 133, 203⟩ ⟨576, 30, 54, 0, 0, 0, 0⟩) first_block_checked_passing1) m ((by decide : ∀ m ∈ [5, 4, 4, 4, 4, 4], m ∈ [4, 5]) m q)) first_cover_sum_passing1 first_cover_checked_passing1, threeE nearCounts_checked (feeds 6 8 8 16 84 64 weights_passing1 ⟨399, 255, 140, 203⟩ ⟨576, 56, 143, 0, 0, 0, 0⟩) first_nearest_checked_passing1⟩

theorem second_polynomial_passing1 : LevelBound secondLevel 6 8 84 0 64 (pts 0 weights_passing1) 13 (16380103 / 2 ^ 153 + 780671 / 2 ^ 155) := ⟨5, _, _, ⟨rfl, Rat.le_refl⟩, seenE (by decide) rfl (fun m q => (oneL (L := secondLevel) (o := ⟨576, 42, 78, 32, 54, 166, 221⟩) second_block_checked_passing1) m ((by decide : ∀ m ∈ [7, 0, 2, 2, 3, 4, 7, 7], m ∈ [0, 2, 3, 4, 7]) m q)) second_cover_sum_passing1 second_cover_checked_passing1, (InnerBlock.four (v := ⟨301, 0, 619, 260, 520⟩) (S := 888) (diagonal 6 8 16 84 64 weights_passing1 994 1024 576) rfl second_nearest_checked_passing1).more⟩

end ShannonKEM.Slots.Level1
