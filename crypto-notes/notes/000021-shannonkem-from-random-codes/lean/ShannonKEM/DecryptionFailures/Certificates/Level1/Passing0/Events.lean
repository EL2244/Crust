import ShannonKEM.DecryptionFailures.OneBlock.Numerals
import ShannonKEM.DecryptionFailures.NotCovered.Computation
import ShannonKEM.DecryptionFailures.OneBlock.Moments.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level1.Levels
import ShannonKEM.DecryptionFailures.Certificates.Level1.Passing0.Weights
/-! The sums that bound the four failure events, evaluated for the keys that pass the overlap test
with a total overlap from 0 to 2530. -/
namespace ShannonKEM.Slots.Level1
open ReedSolomon InnerBlock
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

noncomputable def firstNumerals_passing0 : ℕ → Nums := cutNums [0x40cc9b00, 0x3ffe5800, 0x3f9b1900, 0x3eba7380, 0x3ddccf00, 0x3d806e00] [0x42cd4a80, 0x4386ae00, 0x43af7c80, 0x43e30f80, 0x4491de80, 0x44ba1980, 0x44ebbf00, 0x45944200, 0x45b92400] 4
  [(4, [0x47c4af00, 0x47a32500, 0x46c58100, 0x45e85d80, 0x4587af80, 0x449d4880, 0x43b4f380, 0x42ce9b00, 0x41ea1a80]),
  (5, [0x47cdb980, 0x47b1e480, 0x47974580, 0x46c7c080, 0x45e94880, 0x45873580, 0x449b8d80, 0x43b19b80, 0x42c93e80])]

noncomputable def secondNumerals_passing0 : ℕ → Nums := cutNums [0x3aa1c000, 0x38935e00, 0x36e58d80, 0x35adbb80, 0x3481fe00, 0x32bc0f00, 0x30fe9180, 0x2fa1a100] [0x3cf6f800, 0x3dad4900, 0x3df17d80, 0x3ea71a80, 0x3ee5a580, 0x3f9cb180, 0x3fd45380, 0x408ed780, 0x40bed380, 0x40fd1f00, 0x41a6ad80, 0x41d9f100, 0x428d7700, 0x42b65380, 0x42e94d00, 0x43943080, 0x43bae500, 0x43ea0280, 0x44917180, 0x44b37d00, 0x44dbe780, 0x4585bd80, 0x45a18180, 0x45c1a300, 0x45e68000, 0x46883680, 0x469fd880, 0x46ba4200, 0x46d78380, 0x46f7a080, 0x478d4880, 0x47a01e00, 0x47b43c00, 0x47c98700, 0x47dfda80, 0x47f70b00, 0x48877400, 0x48939c80, 0x489fe200, 0x48ac2580] 3
  [(0, [0x46857000, 0x45a5e480, 0x44ccdd00, 0x43fb4880, 0x43991080, 0x42b93280, 0x41de8700, 0x4184c300, 0x409d4d80, 0x3fb91000, 0x3ed82c00, 0x3dfab300, 0x3d905200, 0x3ca4f380, 0x3bbb2600, 0x3ad2c380, 0x39eb9700, 0x3982af00, 0x388fe300, 0x379d3800, 0x36aa7800, 0x35b76900, 0x34c3cd00, 0x33cf6500, 0x32d9f180, 0x31e33680, 0x30eafc80, 0x2ff11300, 0x2ef55200, 0x2df79c00, 0x2cf7df80, 0x2bf61780, 0x2af24c80, 0x29ec9300, 0x28e50c80, 0x27dbe480, 0x26d15180, 0x25c59100, 0x24b8e800, 0x23aba180]),
  (2, [0x46857000, 0x45a5e480, 0x44ccdd00, 0x43fb4880, 0x43991080, 0x42b93280, 0x41e0e000, 0x418b8600, 0x40abc180, 0x3fd1f980, 0x3efeea00, 0x3e99a800, 0x3db7f000, 0x3cdaa200, 0x3c810300, 0x3b972980, 0x3aafd780, 0x39cb1000, 0x38e8c880, 0x38847200, 0x37959780, 0x36a77180, 0x35b9f200, 0x34ccef00, 0x33e02480, 0x32f34680, 0x32830080, 0x318bfd00, 0x30946b80, 0x2f9c1e00, 0x2ea2e800, 0x2da85700, 0x2cac6c00, 0x2baf2e00, 0x2ab08a80, 0x29b07780, 0x28aef580, 0x27ac0f00, 0x26a7de00, 0x25a27d00]),
  (3, [0x46857000, 0x45a5e480, 0x44de3280, 0x448d8f00, 0x43b32600, 0x42e12e00, 0x428c8e00, 0x41ae4280, 0x40d68f00, 0x40832c80, 0x3f9f4580, 0x3ec00800, 0x3de5e500, 0x3d88a300, 0x3ca14180, 0x3bbcf180, 0x3adbc800, 0x39fd9500, 0x39913480, 0x38a51200, 0x37ba4200, 0x36d09800, 0x35e7d900, 0x34ffbd00, 0x348bf780, 0x33980780, 0x32a3d900, 0x31af3480, 0x30b9df00, 0x2fc37700, 0x2ecbd800, 0x2dd2e180, 0x2cd86680, 0x2bdc4400, 0x2ade5f80, 0x29deac00, 0x28dd2a00, 0x27d9ec80, 0x26d51d80, 0x25cebd80]),
  (4, [0x46857000, 0x45aff600, 0x44fe6000, 0x44b37e80, 0x43ed8500, 0x43953900, 0x42ba3780, 0x41e6b600, 0x418deb80, 0x40ad6380, 0x3fd25b80, 0x3efd6b00, 0x3e979200, 0x3db40500, 0x3cd44800, 0x3bf88600, 0x3b906c80, 0x3aa6a180, 0x39bed780, 0x38d8f380, 0x37f4cc80, 0x37891280, 0x36985800, 0x35a80700, 0x34b7d100, 0x33c78700, 0x32d6e680, 0x31e5a580, 0x30f37900, 0x30800a80, 0x2f859880, 0x2e8a4580, 0x2d8df380, 0x2c908b80, 0x2b91fd80, 0x2a924100, 0x29914500, 0x288f3580, 0x278c3f00, 0x2688b380]),
  (7, [0x46b25b80, 0x468b4a80, 0x45d44a80, 0x459fb100, 0x44eafa00, 0x44a93c00, 0x43f14d00, 0x43a95a00, 0x42e1c480, 0x428ce500, 0x41aab800, 0x40cd6a80, 0x3ff56d80, 0x3f919480, 0x3eab7980, 0x3dc88600, 0x3ce8cb80, 0x3c862400, 0x3b997400, 0x3aae4000, 0x39c46480, 0x38dbb080, 0x37f3e480, 0x37865a00, 0x3692e280, 0x359f5880, 0x34ab8500, 0x33b72e00, 0x32c21780, 0x31cc0600, 0x30d4c180, 0x2fdc1900, 0x2ee1e380, 0x2de60800, 0x2ce88400, 0x2be97800, 0x2ae94380, 0x29e8b780, 0x28e97a80, 0x27eed000])]

theorem first_block_checked_passing0 : (lines 6 8 8 16 84 64 weights_passing0 ⟨228, 114, 133, 203⟩ ⟨576, 30, 54, 0, 0, 0, 0⟩) (cert1E firstLevel firstNumerals_passing0 [4, 5] ⟨228, 114, 133, 203⟩ fun _ _ x => x.f) = true := by decide +kernel

theorem first_cover_sum_passing0 : partE firstLevel 11 firstNumerals_passing0 [4, 4, 4, 4, 4] 0 2 (12705190 * 2 ^ 1282) = true := by decide +kernel

theorem first_cover_checked_passing0 : cert2E firstLevel 11 firstNumerals_passing0 [4, 4, 4, 4, 4] (12705190 * 2 ^ 1282) (12705190 / 2 ^ 158) = true := by decide +kernel

theorem first_nearest_checked_passing0 : (lines 6 8 8 16 84 64 weights_passing0 ⟨399, 255, 139, 203⟩ ⟨576, 56, 143, 0, 0, 0, 0⟩) (cert3E firstLevel 13 11 ⟨399, 255, 139, 203⟩ ⟨189, 0, 252, 220, 440⟩ 16 189 nearCounts (929640 / 2 ^ 149)) = true := by decide +kernel

theorem second_block_checked_passing0 : linesE 6 8 16 84 64 weights_passing0 ⟨362, 290, 133, 221⟩ ⟨576, 42, 78, 32, 54, 166, 221⟩ (fun X e => cert1E secondLevel secondNumerals_passing0 [0, 2, 3, 4, 7] ⟨362, 290, 133, 221⟩ (InnerBlock.tail 16 ⟨362, 290, 133, 221⟩ 166 221
  0xf3c00002114924c000030d5565c00004515d969b00051659c75e0005d969b8229c061a79f8e5a406dd7e2968b0079f8a5a2b000822928aee0008a59eab80000967aadc800009eab70d00000a6cbf4000000b2fcf7000000bf2dc0000000c75e80000000d39000000000dfd000000000eff000000000f80000000000fc0000000000000000000000000000000000000000000000 e) X) = true := by decide +kernel

theorem second_cover_sum_passing0 : partE secondLevel 5 secondNumerals_passing0 [0, 2, 2, 3, 4, 7, 7] 0 8 (13995938 * 2 ^ 1287) = true := by decide +kernel

theorem second_cover_checked_passing0 : cert2E secondLevel 5 secondNumerals_passing0 [0, 2, 2, 3, 4, 7, 7] (13995938 * 2 ^ 1287) (13995938 / 2 ^ 153) = true := by decide +kernel

theorem second_nearest_checked_passing0 : (diag 6 8 16 84 64 weights_passing0 994 1024 576) (cert4 secondLevel 13 5 994 888 ⟨301, 0, 614, 260, 520⟩ (702005 / 2 ^ 155)) = true := by decide +kernel

end ShannonKEM.Slots.Level1
