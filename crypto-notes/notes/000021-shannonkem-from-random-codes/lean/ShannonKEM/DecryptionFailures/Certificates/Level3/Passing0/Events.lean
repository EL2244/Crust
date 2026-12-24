import ShannonKEM.DecryptionFailures.OneBlock.Numerals
import ShannonKEM.DecryptionFailures.NotCovered.Computation
import ShannonKEM.DecryptionFailures.OneBlock.Moments.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level3.Levels
import ShannonKEM.DecryptionFailures.Certificates.Level3.Passing0.Weights
/-! The sums that bound the four failure events, evaluated for the keys that pass the overlap test
with a total overlap from 0 to 5106. -/
namespace ShannonKEM.Slots.Level3
open ReedSolomon InnerBlock
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

noncomputable def firstNumerals_passing0 : ℕ → Nums := cutNums [0x3d843900, 0x3c96b280, 0x3ba95f00, 0x3abbd480, 0x39cdaa80, 0x38de7e80] [0x3fcc5a00, 0x40884880, 0x40b4da00, 0x40eec580, 0x419cd000, 0x41cce980, 0x42853080, 0x42ac3e80, 0x42dd9580, 0x438dc800] 5
  [(3, [0x47c24780, 0x46f76180, 0x469cac80, 0x45c56d00, 0x44f77d00, 0x449a5080, 0x43bf6f80, 0x42ec3f80, 0x42910480, 0x41b11c80]),
  (5, [0x488de400, 0x4882c980, 0x47eae000, 0x47a6a100, 0x46d0e980, 0x46824600, 0x45a19c80, 0x44c77100, 0x43f4d900, 0x43958480])]

noncomputable def secondNumerals_passing0 : ℕ → Nums := cutNums [0x35ce3e80, 0x32dc9400, 0x31946f00, 0x2fd6eb80, 0x2e9d0b80, 0x2ce33780, 0x2ba59380, 0x29f3e480] [0x38e33c80, 0x399fb600, 0x39df6080, 0x3a9b6d00, 0x3ad73280, 0x3b943800, 0x3bcb2100, 0x3c8a7980, 0x3cbbd280, 0x3cfd6e00, 0x3daa1680, 0x3de31c00, 0x3e96d380, 0x3ec74600, 0x3f82f180, 0x3fab2c80, 0x3fde9200, 0x408fed00, 0x40b92480, 0x40ece280, 0x4196ba00, 0x41bec680, 0x41f02900, 0x42965880, 0x42bb3880, 0x42e7df00, 0x438ece80, 0x43aef300, 0x43d52900, 0x44812780, 0x449ba800, 0x44ba9400, 0x44de6d80, 0x4583dd80, 0x459b8180, 0x45b66480, 0x45d4c680, 0x45f6e380, 0x468e7880, 0x46a38d00, 0x46bac180, 0x46d42100, 0x46efb000, 0x4786b580, 0x4796a280, 0x47a79580, 0x47b97f00, 0x47cc4b00, 0x47dfe180, 0x47f42700, 0x48847d00, 0x488f1c80, 0x4899de00] 4
  [(0, [0x45f75f80, 0x45a1e880, 0x44d2f200, 0x4488c500, 0x43b08280, 0x42e2b380, 0x4290e100, 0x41b84580, 0x40e93980, 0x4092dc80, 0x3fb80880, 0x3ee57400, 0x3e8e5180, 0x3dafa500, 0x3cd7a900, 0x3c83b680, 0x3ba00b80, 0x3ac17380, 0x39e89880, 0x398b1700, 0x38a57480, 0x37c3c300, 0x36e65d80, 0x3686ce00, 0x359ce780, 0x34b59f00, 0x33d11100, 0x32ef5200, 0x32883580, 0x319a2d00, 0x30ad8680, 0x2fc23280, 0x2ed81700, 0x2def1400, 0x2d837f00, 0x2c8fd100, 0x2b9c6180, 0x2aa90f00, 0x29b5b400, 0x28c22880, 0x27ce4180, 0x26d9d480, 0x25e4b580, 0x24eebb80, 0x23f7be00, 0x22ff9800, 0x22831500, 0x2185ac80, 0x20878800, 0x1f88a180, 0x1e88f700, 0x1d888b80, 0x1c876900]),
  (3, [0x46804980, 0x45c01b00, 0x45836280, 0x44b0c700, 0x43ed2a80, 0x439e9880, 0x42d36700, 0x428c6680, 0x41b9ce00, 0x40f4de80, 0x40a0a500, 0x3fd1f180, 0x3f88a400, 0x3eb12780, 0x3de4c600, 0x3d932480, 0x3cbc8f80, 0x3bf0c080, 0x3b992880, 0x3ac1fd00, 0x39f4f500, 0x399a4000, 0x38c1d280, 0x37f31b00, 0x37984400, 0x36be9980, 0x35ee7480, 0x35951280, 0x34baa300, 0x33ea2480, 0x33934400, 0x32b9d980, 0x31eb3080, 0x31954800, 0x30be5680, 0x2ff3c000, 0x2f9c7180, 0x2ec97880, 0x2e820a00, 0x2da7fc00, 0x2cd8d100, 0x2c8b5d00, 0x2bb00180, 0x2ad56980, 0x29edbd80, 0x28f54680, 0x27fb9480, 0x27804700, 0x26820f80, 0x25831d80, 0x24837000, 0x23830880, 0x2281f180]),
  (7, [0x478f3080, 0x46ee8700, 0x46c84880, 0x46a9da80, 0x468fdf80, 0x45c5cc80, 0x4583e500, 0x44b29200, 0x43f46d00, 0x439f8900, 0x42cd8d80, 0x4284aa00, 0x41ab6d80, 0x40dd9a80, 0x408f3380, 0x3fb8ed80, 0x3eee8200, 0x3e998c80, 0x3dc55000, 0x3cfcfb00, 0x3ca1ba80, 0x3bce3700, 0x3b832180, 0x3aa65880, 0x39d27e00, 0x3984de00, 0x38a75f80, 0x37d26f00, 0x37841180, 0x36a58d00, 0x35cf5180, 0x3581bb00, 0x34a25180, 0x33cb1f00, 0x32fe3400, 0x329f2e00, 0x31c79400, 0x30fa8f80, 0x309d8300, 0x2fc65400, 0x2efa1400, 0x2e9ddd80, 0x2dc78300, 0x2cfc5180, 0x2c9f9a00, 0x2bc9d780, 0x2aff1a80, 0x2aa10c00, 0x29cb0900, 0x28ff7900, 0x28a05900, 0x27c8bc80, 0x26fa3100])]

theorem first_block_checked_passing0 : (lines 6 8 8 16 112 64 weights_passing0 ⟨234, 120, 195, 279⟩ ⟨744, 30, 60, 0, 0, 0, 0⟩) (cert1E firstLevel firstNumerals_passing0 [3, 5] ⟨234, 120, 195, 279⟩ fun _ _ x => x.f) = true := by decide +kernel

theorem first_cover_sum_passing0 : partE firstLevel 13 firstNumerals_passing0 [3, 3, 3, 3, 5] 0 4 (9535638 * 2 ^ 1603) = true := by decide +kernel

theorem first_cover_checked_passing0 : cert2E firstLevel 13 firstNumerals_passing0 [3, 3, 3, 3, 5] (9535638 * 2 ^ 1603) (9535638 / 2 ^ 221) = true := by decide +kernel

theorem first_nearest_checked_passing0 : (lines 6 8 8 16 112 64 weights_passing0 ⟨550, 317, 195, 279⟩ ⟨744, 56, 205, 0, 0, 0, 0⟩) (cert3E firstLevel 17 13 ⟨550, 317, 195, 279⟩ ⟨267, 0, 344, 300, 600⟩ 16 265 nearCounts (552016 / 2 ^ 222)) = true := by decide +kernel

theorem second_block_checked_passing0 : linesE 6 8 16 112 64 weights_passing0 ⟨340, 268, 195, 299⟩ ⟨744, 36, 90, 26, 44, 241, 299⟩ (fun X e => cert1E secondLevel secondNumerals_passing0 [0, 3, 7] ⟨340, 268, 195, 299⟩ (InnerBlock.tail 16 ⟨340, 268, 195, 299⟩ 241 299
  0x0 e) X) = true := by decide +kernel

theorem second_cover_sum_passing0 : partE secondLevel 6 secondNumerals_passing0 [0, 3, 3, 3, 7, 7, 7] 0 11 (15121361 * 2 ^ 1604) = true := by decide +kernel

theorem second_cover_checked_passing0 : cert2E secondLevel 6 secondNumerals_passing0 [0, 3, 3, 3, 7, 7, 7] (15121361 * 2 ^ 1604) (15121361 / 2 ^ 220) = true := by decide +kernel

theorem second_nearest_checked_passing0 : (diag 6 8 16 112 64 weights_passing0 1162 1512 744) (cert4 secondLevel 17 6 1162 1056 ⟨411, 0, 810, 420, 840⟩ (721209 / 2 ^ 212)) = true := by decide +kernel

end ShannonKEM.Slots.Level3
