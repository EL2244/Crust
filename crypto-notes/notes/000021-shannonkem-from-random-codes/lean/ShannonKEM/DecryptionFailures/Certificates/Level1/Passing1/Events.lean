import ShannonKEM.DecryptionFailures.OneBlock.Numerals
import ShannonKEM.DecryptionFailures.NotCovered.Computation
import ShannonKEM.DecryptionFailures.OneBlock.Moments.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level1.Levels
import ShannonKEM.DecryptionFailures.Certificates.Level1.Passing1.Weights
/-! The sums that bound the four failure events, evaluated for the keys that pass the overlap test
with a total overlap from 2530 to 2800. -/
namespace ShannonKEM.Slots.Level1
open ReedSolomon InnerBlock
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

noncomputable def firstNumerals_passing1 : ℕ → Nums := cutNums [0x40c98100, 0x3ffb1a80, 0x3f999c00, 0x3eb93a80, 0x3ddc0500, 0x3d805600] [0x42c72800, 0x43824f80, 0x43a95a00, 0x43da9100, 0x448c0f80, 0x44b24100, 0x44e14480, 0x458d5680, 0x45b01980] 4
  [(4, [0x47c28680, 0x47a1a100, 0x46c44d00, 0x45e73900, 0x45872d80, 0x449ce280, 0x43b4b700, 0x42ce9800, 0x41ea6280]),
  (5, [0x47cb5380, 0x47af9900, 0x47954c80, 0x46c63400, 0x45e7c000, 0x45867b80, 0x449ae880, 0x43b11780, 0x42c8e980])]

noncomputable def secondNumerals_passing1 : ℕ → Nums := cutNums [0x3aa35680, 0x3897bb80, 0x36edda00, 0x35b51500, 0x34883d80, 0x32c62580, 0x3186c480, 0x2fabf580] [0x3cf79900, 0x3dad3980, 0x3df0b400, 0x3ea61200, 0x3ee38e80, 0x3f9acf80, 0x3fd12800, 0x408c4b00, 0x40badf00, 0x40f72580, 0x41a24480, 0x41d38e80, 0x4288ec80, 0x42aff800, 0x42e08700, 0x438e3780, 0x43b2de00, 0x43df5980, 0x448a7280, 0x44aa6880, 0x44d03f00, 0x44fcab80, 0x45983180, 0x45b60a80, 0x45d83400, 0x45fef780, 0x46954980, 0x46ad9a80, 0x46c87c00, 0x46e5f000, 0x4782f700, 0x47942e00, 0x47a68b80, 0x47b9f480, 0x47ce4980, 0x47e36300, 0x47f91400, 0x48879600, 0x4892ba80, 0x489ddd00, 0x48a8e180] 3
  [(0, [0x4684a700, 0x45a50a80, 0x44cbf780, 0x43fa6080, 0x4398a100, 0x42b8d000, 0x41de3c80, 0x4184b100, 0x409d5800, 0x3fb94280, 0x3ed89380, 0x3dfb5f80, 0x3d90d400, 0x3ca5ab80, 0x3bbc1f00, 0x3ad40a80, 0x39ed3980, 0x3983b500, 0x38912480, 0x379ebc80, 0x36ac4600, 0x35b98680, 0x34c63f80, 0x33d23080, 0x32dd1880, 0x31e6bb00, 0x30eedd80, 0x2ff54d80, 0x2ef9e180, 0x2dfc7a80, 0x2cfd0400, 0x2bfb7780, 0x2af7dc80, 0x29f24580, 0x28ead300, 0x27e1b100, 0x26d71480, 0x25cb3c00, 0x24be6c80, 0x23b0f200, 0x22a31e80]),
  (2, [0x4684a700, 0x45a50a80, 0x44cbf780, 0x43fa6080, 0x4398a100, 0x42b8d000, 0x41deca00, 0x418a4680, 0x40aa4a00, 0x3fd04600, 0x3efcf800, 0x3e988f80, 0x3db6b900, 0x3cd94f00, 0x3c804e00, 0x3b966d80, 0x3aaf1900, 0x39ca5680, 0x38e81d00, 0x38842880, 0x37956080, 0x36a74b80, 0x35b9ed00, 0x34cd1380, 0x33e07c80, 0x32f3db00, 0x32836e00, 0x318c9280, 0x30952c80, 0x2f9d0f00, 0x2ea40b80, 0x2da99d80, 0x2cade680, 0x2bb0dc80, 0x2ab26b80, 0x29b28700, 0x28b12f00, 0x27ae6d00, 0x26aa5780, 0x25a4ee00, 0x249e3d00]),
  (3, [0x4684a700, 0x45a50a80, 0x44daeb80, 0x448b8180, 0x43b09a00, 0x42de0c80, 0x428aa500, 0x41abf480, 0x40d3cd00, 0x40818a80, 0x3f9d5b00, 0x3ebdcf00, 0x3de35880, 0x3d873100, 0x3c9fa300, 0x3bbb2700, 0x3ad9d380, 0x39fb7780, 0x39901600, 0x38a3e800, 0x37b91280, 0x36cf6a00, 0x35e6b500, 0x34fead00, 0x348b7f00, 0x3397a400, 0x32a39080, 0x31af0d00, 0x30b9df00, 0x2fc39e80, 0x2ecc3100, 0x2dd36f80, 0x2cd92d80, 0x2bdd4500, 0x2adf9a80, 0x29e01f80, 0x28ded280, 0x27dbc280, 0x26d70d00, 0x25d0bc00, 0x24c99580]),
  (4, [0x4684a700, 0x45ad1780, 0x44f9de00, 0x44b03100, 0x43e92600, 0x43928480, 0x42b6e600, 0x41e2ac00, 0x418b7b80, 0x40aa7980, 0x3fcee780, 0x3ef95d00, 0x3e953600, 0x3db14d80, 0x3cd12e80, 0x3bf50680, 0x3b8e7800, 0x3aa47880, 0x39bc7b80, 0x38d66800, 0x37f21600, 0x3787a580, 0x3696de00, 0x35a68580, 0x34b64d00, 0x33c60980, 0x32d57700, 0x31e44d80, 0x30f24080, 0x2fff0480, 0x2f852900, 0x2e89f180, 0x2d8dbf00, 0x2c907880, 0x2b920d00, 0x2a927100, 0x29919600, 0x288fa280, 0x278cbd80, 0x26893100, 0x25858280]),
  (7, [0x46af8380, 0x4688d700, 0x45d03980, 0x459c6b80, 0x44e61100, 0x44a5c000, 0x43ec9e00, 0x43a69280, 0x42dc4d00, 0x4288b100, 0x41a5af00, 0x40c76e80, 0x3fee6000, 0x3f8d7500, 0x3ea6b180, 0x3dc30680, 0x3ce28600, 0x3c829880, 0x3b957b00, 0x3aa9d680, 0x39bf8900, 0x38d66400, 0x37ee2a80, 0x37834980, 0x368fa280, 0x359bef00, 0x34a7f980, 0x33b38880, 0x32be6100, 0x31c84900, 0x30d10880, 0x2fd86d00, 0x2ede4e80, 0x2de29080, 0x2ce52c00, 0x2be63b00, 0x2ae60b80, 0x29e55100, 0x28e57800, 0x27e95000, 0x26f66380])]

theorem first_block_checked_passing1 : (lines 6 8 8 16 84 64 weights_passing1 ⟨228, 114, 133, 203⟩ ⟨576, 30, 54, 0, 0, 0, 0⟩) (cert1E firstLevel firstNumerals_passing1 [4, 5] ⟨228, 114, 133, 203⟩ fun _ _ x => x.f) = true := by decide +kernel

theorem first_cover_sum_passing1 : partE firstLevel 11 firstNumerals_passing1 [4, 4, 4, 4, 4] 0 2 (11720553 * 2 ^ 1282) = true := by decide +kernel

theorem first_cover_checked_passing1 : cert2E firstLevel 11 firstNumerals_passing1 [4, 4, 4, 4, 4] (11720553 * 2 ^ 1282) (11720553 / 2 ^ 158) = true := by decide +kernel

theorem first_nearest_checked_passing1 : (lines 6 8 8 16 84 64 weights_passing1 ⟨399, 255, 140, 203⟩ ⟨576, 56, 143, 0, 0, 0, 0⟩) (cert3E firstLevel 13 11 ⟨399, 255, 140, 203⟩ ⟨189, 0, 255, 220, 440⟩ 16 189 nearCounts (883663 / 2 ^ 149)) = true := by decide +kernel

theorem second_block_checked_passing1 : linesE 6 8 16 84 64 weights_passing1 ⟨362, 290, 133, 221⟩ ⟨576, 42, 78, 32, 54, 166, 221⟩ (fun X e => cert1E secondLevel secondNumerals_passing1 [0, 2, 3, 4, 7] ⟨362, 290, 133, 221⟩ (InnerBlock.tail 16 ⟨362, 290, 133, 221⟩ 166 221
  0xf3c00000114934c000030d5565c00004515d969b00051659c75e0005d969b8229c061a79f8e5a406dd7e2968b0079f8a5a2b000822928aee0008a59eab80000967aadc800009eab70d00000a6cbf4000000b2fcf7000000bf2dc0000000c75e80000000d39000000000dfd000000000eff000000000f80000000000fc0000000000000000000000000000000000000000000000 e) X) = true := by decide +kernel

theorem second_cover_sum_passing1 : partE secondLevel 5 secondNumerals_passing1 [0, 2, 2, 3, 4, 7, 7] 0 8 (16380103 * 2 ^ 1287) = true := by decide +kernel

theorem second_cover_checked_passing1 : cert2E secondLevel 5 secondNumerals_passing1 [0, 2, 2, 3, 4, 7, 7] (16380103 * 2 ^ 1287) (16380103 / 2 ^ 153) = true := by decide +kernel

theorem second_nearest_checked_passing1 : (diag 6 8 16 84 64 weights_passing1 994 1024 576) (cert4 secondLevel 13 5 994 888 ⟨301, 0, 619, 260, 520⟩ (780671 / 2 ^ 155)) = true := by decide +kernel

end ShannonKEM.Slots.Level1
