import ShannonKEM.DecryptionFailures.OneBlock.Numerals
import ShannonKEM.DecryptionFailures.NotCovered.Computation
import ShannonKEM.DecryptionFailures.OneBlock.Moments.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level1.Levels
import ShannonKEM.DecryptionFailures.Certificates.Level1.Passing2.Weights
/-! The sums that bound the four failure events, evaluated for the keys that pass the overlap test
with a total overlap from 2800 to 2910. -/
namespace ShannonKEM.Slots.Level1
open ReedSolomon InnerBlock
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

noncomputable def firstNumerals_passing2 : ℕ → Nums := cutNums [0x40c76f00, 0x3ff8b880, 0x3f985c00, 0x3eb7f600, 0x3ddacb00, 0x3cff8100] [0x42c3fb80, 0x43802180, 0x43a66400, 0x43d69600, 0x44896a00, 0x44aec480, 0x44dcb880, 0x458a6680, 0x45ac5700] 4
  [(4, [0x47c1dd00, 0x47a11d00, 0x46c3f080, 0x45e6e480, 0x45870b00, 0x449ccb00, 0x43b4af80, 0x42cea580, 0x41ea8b00]),
  (5, [0x47ca9d00, 0x47aee480, 0x4794a780, 0x46c5b800, 0x45e74780, 0x45864400, 0x449ab980, 0x43b0f480, 0x42c8d780])]

noncomputable def secondNumerals_passing2 : ℕ → Nums := cutNums [0x3aa34200, 0x3898fd80, 0x36f0a100, 0x35b7d280, 0x348ac200, 0x32ca7c80, 0x318a3600, 0x2fb0fe80] [0x3cf66100, 0x3dac2b00, 0x3deef600, 0x3ea4af00, 0x3ee16900, 0x3f993000, 0x3fcec000, 0x408a8a80, 0x40b85b80, 0x40f39800, 0x419fca80, 0x41d02680, 0x42869b80, 0x42acdb00, 0x42dc6380, 0x438b7e80, 0x43af5300, 0x43dac900, 0x44878900, 0x44a6ba80, 0x44cba400, 0x44f6f500, 0x4594af00, 0x45b1c400, 0x45d30a80, 0x45f8ca80, 0x46919f80, 0x46a94a80, 0x46c37380, 0x46e01d00, 0x46ff3c80, 0x47905e80, 0x47a23c00, 0x47b51f00, 0x47c8e680, 0x47dd6e00, 0x47f28900, 0x48840480, 0x488edd00, 0x4899b300, 0x48a46d00] 3
  [(0, [0x46845f00, 0x45a4c080, 0x44cbaf00, 0x43fa1e80, 0x43988780, 0x42b8c280, 0x41de4180, 0x4184c080, 0x409d7980, 0x3fb97b80, 0x3ed8eb00, 0x3dfbdd00, 0x3d912a00, 0x3ca61e00, 0x3bbcb380, 0x3ad4c600, 0x39ee2200, 0x39844280, 0x3891ce80, 0x379f8580, 0x36ad3080, 0x35ba9480, 0x34c77200, 0x33d38880, 0x32de9700, 0x31e85e80, 0x30f0a500, 0x2ff73700, 0x2efbea00, 0x2dfe9d80, 0x2cff3d00, 0x2bfdc200, 0x2afa3200, 0x29f4a080, 0x28ed2d80, 0x27e40480, 0x26d95b80, 0x25cd7080, 0x24c08a00, 0x23b2f300, 0x22a4ff80]),
  (2, [0x46845f00, 0x45a4c080, 0x44cbaf00, 0x43fa1e80, 0x43988780, 0x42b8c280, 0x41de4180, 0x4189d500, 0x40a9c600, 0x3fcfaf00, 0x3efc4d80, 0x3e983000, 0x3db65080, 0x3cd8de80, 0x3c801280, 0x3b963000, 0x3aaedb00, 0x39ca1a00, 0x38e7e400, 0x38840f80, 0x37954c80, 0x36a73a00, 0x35b9e380, 0x34cd1400, 0x33e08880, 0x32f3f480, 0x32838200, 0x318caf00, 0x30955280, 0x2f9d3d80, 0x2ea44400, 0x2da9dc00, 0x2cae2e00, 0x2bb12c80, 0x2ab2c280, 0x29b2e500, 0x28b19280, 0x27aed500, 0x26aac280, 0x25a55800, 0x249ea600]),
  (3, [0x46845f00, 0x45a4c080, 0x44d99200, 0x448aa880, 0x43af8c00, 0x42dcbf80, 0x4289da80, 0x41aaff00, 0x40d2a800, 0x4080dc80, 0x3f9c8f00, 0x3ebce200, 0x3de24780, 0x3d869500, 0x3c9ef380, 0x3bba6280, 0x3ad8fa80, 0x39fa8780, 0x398f9400, 0x38a35c80, 0x37b87e80, 0x36cecf00, 0x35e61480, 0x34fe0880, 0x348b2c00, 0x33975100, 0x32a33f80, 0x31aebe80, 0x30b99480, 0x2fc35700, 0x2ecbef80, 0x2dd33500, 0x2cd8fa00, 0x2bdd1980, 0x2adf7780, 0x29e00500, 0x28debf80, 0x27dbb780, 0x26d70780, 0x25d0bb00, 0x24c99700]),
  (4, [0x46845f00, 0x45ac0280, 0x44f80a00, 0x44aec780, 0x43e73980, 0x43915180, 0x42b56a80, 0x41e0db00, 0x418a6180, 0x40a92700, 0x3fcd5480, 0x3ef78100, 0x3e941f80, 0x3db00a80, 0x3ccfbb00, 0x3bf35e80, 0x3b8d8880, 0x3aa36c80, 0x39bb5180, 0x38d51f80, 0x37f0af00, 0x3786e300, 0x36960d00, 0x35a5a700, 0x34b56180, 0x33c51300, 0x32d47780, 0x31e34680, 0x30f13480, 0x2ffdf600, 0x2f84a180, 0x2e896b00, 0x2d8d3a80, 0x2c8ff780, 0x2b919000, 0x2a91f900, 0x29912380, 0x288f3580, 0x278c5680, 0x2688ce00, 0x25852100]),
  (7, [0x46ae1a00, 0x4687ab00, 0x45ce6500, 0x459b1080, 0x44e40f80, 0x44a3d780, 0x43e95e80, 0x43a40180, 0x42d8cb80, 0x42867d80, 0x41a30080, 0x40c43280, 0x3fea8300, 0x3f8b2b80, 0x3ea40280, 0x3dbfe800, 0x3cdeed00, 0x3c808980, 0x3b932580, 0x3aa73580, 0x39bc9980, 0x38d32380, 0x37ea9780, 0x37815680, 0x368d8680, 0x3599ab80, 0x34a59080, 0x33b0fc80, 0x32bbb500, 0x31c58180, 0x30ce2a00, 0x2fd57d00, 0x2edb5200, 0x2ddf8d80, 0x2ce22780, 0x2be33880, 0x2ae30d80, 0x29e25480, 0x28e27180, 0x27e62200, 0x26f2ce80])]

theorem first_block_checked_passing2 : (lines 6 8 8 16 84 64 weights_passing2 ⟨228, 114, 133, 203⟩ ⟨576, 30, 54, 0, 0, 0, 0⟩) (cert1E firstLevel firstNumerals_passing2 [4, 5] ⟨228, 114, 133, 203⟩ fun _ _ x => x.f) = true := by decide +kernel

theorem first_cover_sum_passing2 : partE firstLevel 11 firstNumerals_passing2 [4, 4, 4, 4, 4] 0 2 (10764015 * 2 ^ 1282) = true := by decide +kernel

theorem first_cover_checked_passing2 : cert2E firstLevel 11 firstNumerals_passing2 [4, 4, 4, 4, 4] (10764015 * 2 ^ 1282) (10764015 / 2 ^ 158) = true := by decide +kernel

theorem first_nearest_checked_passing2 : (lines 6 8 8 16 84 64 weights_passing2 ⟨399, 255, 140, 203⟩ ⟨576, 56, 143, 0, 0, 0, 0⟩) (cert3E firstLevel 13 11 ⟨399, 255, 140, 203⟩ ⟨189, 0, 256, 220, 440⟩ 16 189 nearCounts (830655 / 2 ^ 149)) = true := by decide +kernel

theorem second_block_checked_passing2 : linesE 6 8 16 84 64 weights_passing2 ⟨362, 290, 133, 221⟩ ⟨576, 42, 78, 32, 54, 167, 221⟩ (fun X e => cert1E secondLevel secondNumerals_passing2 [0, 2, 3, 4, 7] ⟨362, 290, 133, 221⟩ (InnerBlock.tail 16 ⟨362, 290, 133, 221⟩ 167 221
  0xf3c00000114934c000030d5565c00004515d969b00051659c75e0005d969b8229c061a79f8e5a406dd7e2968b0079f8a5a2b000822928aee0008a59eab80000967aadc800009eab70d00000a6cbf4000000b2fcf7000000bf2dc0000000c75e80000000d39000000000dfd000000000eff000000000f80000000000fc0000000000000000000000000000000000000000000000 e) X) = true := by decide +kernel

theorem second_cover_sum_passing2 : partE secondLevel 5 secondNumerals_passing2 [0, 2, 2, 3, 4, 7, 7] 0 8 (8589257 * 2 ^ 1288) = true := by decide +kernel

theorem second_cover_checked_passing2 : cert2E secondLevel 5 secondNumerals_passing2 [0, 2, 2, 3, 4, 7, 7] (8589257 * 2 ^ 1288) (8589257 / 2 ^ 152) = true := by decide +kernel

theorem second_nearest_checked_passing2 : (diag 6 8 16 84 64 weights_passing2 994 1024 576) (cert4 secondLevel 13 5 994 888 ⟨301, 0, 622, 260, 520⟩ (803988 / 2 ^ 155)) = true := by decide +kernel

end ShannonKEM.Slots.Level1
