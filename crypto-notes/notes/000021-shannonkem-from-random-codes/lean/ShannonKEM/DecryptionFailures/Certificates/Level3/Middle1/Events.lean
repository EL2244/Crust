import ShannonKEM.DecryptionFailures.OneBlock.Numerals
import ShannonKEM.DecryptionFailures.NotCovered.Computation
import ShannonKEM.DecryptionFailures.OneBlock.Moments.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level3.Levels
import ShannonKEM.DecryptionFailures.Certificates.Level3.Middle1.Weights
/-! The sums that bound the four failure events, evaluated for the keys of the middle class with a
total overlap from 3740 to 3985. -/
namespace ShannonKEM.Slots.Level3
open ReedSolomon InnerBlock
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

noncomputable def firstNumerals_middle1 : ℕ → Nums := cutNums [0x3cbadf80, 0x3bd2ea00, 0x3aeac000, 0x3a80ea80, 0x398bd080, 0x3895d400] [0x3f988100, 0x3fccc380, 0x4088bc80, 0x40b5a500, 0x40f00280, 0x419db700, 0x41ce2800, 0x42860280, 0x42ad4680, 0x42ded280] 5
  [(5, [0x4892ed80, 0x48880c80, 0x47f40280, 0x47a9a180, 0x46d39b80, 0x46834500, 0x45a1fa80, 0x44c6c680, 0x43f29600, 0x43933500])]

noncomputable def secondNumerals_middle1 : ℕ → Nums := cutNums [0x35866480, 0x31fca580, 0x30a4af80, 0x2ee8ac80, 0x2da80c80, 0x2bf30c80, 0x2ab3ba00, 0x29892e80] [0x38988f80, 0x38d88180, 0x3998d380, 0x39d69f00, 0x3a95e800, 0x3ad04b80, 0x3b8ff100, 0x3bc5df80, 0x3c874580, 0x3cb7f300, 0x3cf8c800, 0x3da75080, 0x3ddfd080, 0x3e94e000, 0x3ec4f600, 0x3f819200, 0x3fa98700, 0x3fdc9280, 0x408eb200, 0x40b79900, 0x40eae780, 0x41956f00, 0x41bd0e80, 0x41edd800, 0x4294c580, 0x42b91180, 0x42e4ed00, 0x438ccb80, 0x43ac3600, 0x43d17400, 0x43fd5300, 0x44985580, 0x44b62f80, 0x44d8ab80, 0x45802000, 0x4596b080, 0x45b03f00, 0x45cd0080, 0x45ed2400, 0x46886900, 0x469c1500, 0x46b1a080, 0x46c91000, 0x46e26080, 0x46fd8980, 0x478d3c80, 0x479c8a00, 0x47ac9d00, 0x47bd6100, 0x47cebd00, 0x47e09500, 0x47f2ca00, 0x48829e00, 0x488be380, 0x48952380] 4
  [(0, [0x45fa3000, 0x45a32480, 0x44d3c400, 0x4488ca80, 0x43afe080, 0x42e10b80, 0x428f4880, 0x41b58f00, 0x40e4ed80, 0x408f9d00, 0x3fb34880, 0x3edeb000, 0x3e899980, 0x3da92d80, 0x3cceef00, 0x3bfbce00, 0x3b986780, 0x3ab78480, 0x39dbd080, 0x3982f280, 0x389b2e00, 0x37b6e800, 0x36d66c00, 0x35fa0000, 0x3590f200, 0x34a72580, 0x33bfaf00, 0x32da9a80, 0x31f7e980, 0x318bc980, 0x309cc100, 0x2faec980, 0x2ec1ca80, 0x2dd5a380, 0x2cea2d80, 0x2bff3900, 0x2b8a4900, 0x2a94fd80, 0x299f9a80, 0x28a9fd80, 0x27b40380, 0x26bd8900, 0x25c66b00, 0x24ce8780, 0x23d5c000, 0x22dbf880, 0x21e11900, 0x20e50f00, 0x1fe7ce00, 0x1ee94f00, 0x1de99400, 0x1ce8a900, 0x1be6a680, 0x1ae3bb80, 0x19e03b00]),
  (3, [0x468a2080, 0x45cfbd00, 0x458d9d80, 0x44be8780, 0x43ff9e00, 0x43aaf180, 0x42e3d580, 0x42972f00, 0x41c7e980, 0x4183ad80, 0x40acce00, 0x3fe1e600, 0x3f931480, 0x3ebec900, 0x3df68800, 0x3d9eb080, 0x3ccb5380, 0x3c81c500, 0x3ba51c00, 0x3ad17100, 0x3a847c00, 0x39a73780, 0x38d2a780, 0x38847f80, 0x37a64900, 0x36d09000, 0x3682d800, 0x35a45800, 0x34cec500, 0x34826080, 0x33a4c300, 0x32d0a800, 0x3284a300, 0x31a95080, 0x30d90580, 0x308b5280, 0x2fb38a00, 0x2ee81100, 0x2e95fe00, 0x2dc21880, 0x2cfadd80, 0x2ca08580, 0x2bc77980, 0x2ae93e00, 0x29f6ed00, 0x28fe1c00, 0x28820480, 0x27844e00, 0x2685e400, 0x2586c280, 0x2486ea80, 0x23866280, 0x22853980, 0x21838a00, 0x20818400]),
  (7, [0x47a7c100, 0x4789e780, 0x46e47500, 0x46bef480, 0x469e6d80, 0x45d6e700, 0x4590ff00, 0x44c67600, 0x4488f580, 0x43b3cc80, 0x42ea3180, 0x4298be00, 0x41c75d00, 0x41821700, 0x40a9a400, 0x3fdcea80, 0x3f8f9500, 0x3eba3900, 0x3df0ea80, 0x3d9b6800, 0x3cc7dd00, 0x3c801580, 0x3ba3aa00, 0x3ad07b80, 0x3a846400, 0x39a7a800, 0x38d3bc80, 0x38855e00, 0x37a7a080, 0x36d24480, 0x3683a800, 0x35a4a600, 0x34cdb480, 0x34806b80, 0x33a04c80, 0x32c81a00, 0x31f9bf00, 0x319bf400, 0x30c2ef00, 0x2ff3e300, 0x2f98b800, 0x2ebf7000, 0x2df02900, 0x2d96ba00, 0x2cbd3f00, 0x2bed9680, 0x2b950e00, 0x2abad200, 0x29e9db00, 0x29921f00, 0x28b63980, 0x27e2a580, 0x278c0b80, 0x26aa8800, 0x25c66700])]

theorem first_block_checked_middle1 : (lines 6 8 8 16 112 64 weights_middle1 ⟨244, 130, 192, 279⟩ ⟨744, 32, 66, 0, 0, 0, 0⟩) (cert1E firstLevel firstNumerals_middle1 [5] ⟨244, 130, 192, 279⟩ fun _ _ x => x.f) = true := by decide +kernel

theorem first_cover_sum_middle1 : partE firstLevel 13 firstNumerals_middle1 [5, 5, 5, 5, 5] 0 4 (13159651 * 2 ^ 1598) = true := by decide +kernel

theorem first_cover_checked_middle1 : cert2E firstLevel 13 firstNumerals_middle1 [5, 5, 5, 5, 5] (13159651 * 2 ^ 1598) (13159651 / 2 ^ 226) = true := by decide +kernel

theorem first_nearest_checked_middle1 : (lines 6 8 8 16 112 64 weights_middle1 ⟨550, 317, 196, 279⟩ ⟨744, 56, 205, 0, 0, 0, 0⟩) (cert3E firstLevel 17 13 ⟨550, 317, 196, 279⟩ ⟨267, 0, 350, 320, 620⟩ 16 265 nearCounts (668882 / 2 ^ 228)) = true := by decide +kernel

theorem second_block_checked_middle1 : linesE 6 8 16 112 64 weights_middle1 ⟨340, 268, 192, 299⟩ ⟨744, 36, 90, 26, 44, 240, 299⟩ (fun X e => cert1E secondLevel secondNumerals_middle1 [0, 3, 7] ⟨340, 268, 192, 299⟩ (InnerBlock.tail 16 ⟨340, 268, 192, 299⟩ 240 299
  0x0 e) X) = true := by decide +kernel

theorem second_cover_sum_middle1 : partE secondLevel 6 secondNumerals_middle1 [0, 3, 3, 3, 7, 7, 7] 0 11 (8447364 * 2 ^ 1597) = true := by decide +kernel

theorem second_cover_checked_middle1 : cert2E secondLevel 6 secondNumerals_middle1 [0, 3, 3, 3, 7, 7, 7] (8447364 * 2 ^ 1597) (8447364 / 2 ^ 227) = true := by decide +kernel

theorem second_nearest_checked_middle1 : (diag 6 8 16 112 64 weights_middle1 1162 1532 744) (cert4 secondLevel 17 6 1162 1056 ⟨411, 0, 824, 440, 860⟩ (940919 / 2 ^ 217)) = true := by decide +kernel

end ShannonKEM.Slots.Level3
