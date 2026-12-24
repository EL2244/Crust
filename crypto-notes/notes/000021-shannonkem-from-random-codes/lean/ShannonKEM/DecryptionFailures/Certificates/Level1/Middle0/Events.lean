import ShannonKEM.DecryptionFailures.OneBlock.Numerals
import ShannonKEM.DecryptionFailures.NotCovered.Computation
import ShannonKEM.DecryptionFailures.OneBlock.Moments.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level1.Levels
import ShannonKEM.DecryptionFailures.Certificates.Level1.Middle0.Weights
/-! The sums that bound the four failure events, evaluated for the keys of the middle class with a
total overlap from 0 to 2249. -/
namespace ShannonKEM.Slots.Level1
open ReedSolomon InnerBlock
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

noncomputable def firstNumerals_middle0 : ℕ → Nums := cutNums [0x40ab1880, 0x3fd37000, 0x3eff6e00, 0x3e981880, 0x3db27180, 0x3ccdf400] [0x42b25580, 0x42eb4780, 0x439a1780, 0x43c86200, 0x44815980, 0x44a5c700, 0x44d2ea80, 0x45853080, 0x45a6f980, 0x45cfc780] 4
  [(5, [0x47d37880, 0x47b78e80, 0x479c4680, 0x46cb7280, 0x45ecc780, 0x4588c000, 0x449cc300, 0x43b25380, 0x42c94d00, 0x41e17c00])]

noncomputable def secondNumerals_middle0 : ℕ → Nums := cutNums [0x39fb6300, 0x37d52700, 0x36a13700, 0x34ecd080, 0x33abe100, 0x31f0bf00, 0x309d5400, 0x2ec06600] [0x3cc62980, 0x3d8c3a00, 0x3dc50880, 0x3e896e80, 0x3ebe5400, 0x3f82d600, 0x3fb29180, 0x3ff1ef00, 0x40a2b080, 0x40d93200, 0x418fe980, 0x41bd4d00, 0x41f72980, 0x42a02900, 0x42ce0600, 0x43838780, 0x43a6b100, 0x43d1af00, 0x4482e780, 0x44a23b00, 0x44c79000, 0x44f3ac00, 0x4593aa80, 0x45b1a780, 0x45d42a00, 0x45fb8700, 0x46940380, 0x46acf080, 0x46c89c80, 0x46e70d80, 0x47841e00, 0x47960880, 0x47a93380, 0x47bd8400, 0x47d2d780, 0x47e90400, 0x47ffd900, 0x488b9100, 0x48975180, 0x48a31180, 0x48aeb200] 3
  [(0, [0x4687a880, 0x45a83280, 0x44cf2480, 0x43fd6100, 0x4399e980, 0x42b9b300, 0x41de7f80, 0x41845d00, 0x409c6000, 0x3fb76f00, 0x3ed5a280, 0x3df70380, 0x3d8dc480, 0x3ca18980, 0x3bb6b500, 0x3acd1d80, 0x39e48c80, 0x38fcbe00, 0x388ab000, 0x37970a80, 0x36a33a00, 0x35af0780, 0x34ba3880, 0x33c49200, 0x32cdda00, 0x31d5db00, 0x30dc6300, 0x2fe14980, 0x2ee46c00, 0x2de5b580, 0x2ce51a00, 0x2be29a80, 0x2ade4380, 0x29d82e80, 0x28d07e80, 0x27c76100, 0x26bd0b00, 0x25b1b900, 0x24a5ae00, 0x23993280, 0x228c9700]),
  (2, [0x4687a880, 0x45a83280, 0x44cf2480, 0x43fd6100, 0x4399e980, 0x42b9b300, 0x41e6cf80, 0x418ef480, 0x40afb800, 0x3fd65d80, 0x3f81d680, 0x3e9c2c00, 0x3dba8380, 0x3cdd2900, 0x3c822d80, 0x3b982400, 0x3ab08400, 0x39cb4a80, 0x38e86700, 0x3883da80, 0x37947e00, 0x36a5ea80, 0x35b7b300, 0x34c9d700, 0x33dc1300, 0x32ee1a00, 0x31ff9a00, 0x31881e80, 0x308fd580, 0x2f96c680, 0x2e9cc980, 0x2da1b800, 0x2ca50d00, 0x2ba71600, 0x2aa7c480, 0x29a71380, 0x28a50800, 0x27a1b280, 0x269d3280, 0x2597ba80, 0x24917180]),
  (3, [0x4687a880, 0x45aa6a00, 0x44eac000, 0x44955180, 0x43bca800, 0x42ecb900, 0x42937e80, 0x41b68600, 0x40e04c00, 0x4088da00, 0x3fa5d100, 0x3ec77d80, 0x3dee4a00, 0x3d8d4c80, 0x3ca65c00, 0x3bc27180, 0x3ae19b00, 0x3a81df80, 0x39945800, 0x38a82e80, 0x37bd3e00, 0x36d35580, 0x35ea3600, 0x3580ca00, 0x348c8b80, 0x33982f00, 0x32a37f00, 0x31ae4300, 0x30b84380, 0x2fc13e80, 0x2ec8d980, 0x2dcf1180, 0x2cd3bf80, 0x2bd6c400, 0x2ad80b00, 0x29d78e00, 0x28d55500, 0x27d17c00, 0x26cc3b00, 0x25c5d800, 0x24befa00]),
  (4, [0x4687a880, 0x45bbe380, 0x4588a680, 0x44c18880, 0x44801700, 0x43a0ad80, 0x42c82a80, 0x41f79980, 0x41980780, 0x40b96300, 0x3fe07800, 0x3f86ee80, 0x3ea11000, 0x3dbee000, 0x3ce09180, 0x3c832580, 0x3b980e00, 0x3aaeff80, 0x39c7e900, 0x38e2aa00, 0x37ff1080, 0x378e6d00, 0x369dd800, 0x35ad9600, 0x34bd6080, 0x33ccf200, 0x32dc0e80, 0x31ea6b00, 0x30f7bc80, 0x3081db80, 0x2f870a80, 0x2e8b4b00, 0x2d8e8200, 0x2c909b80, 0x2b918a80, 0x2a914d80, 0x298fe180, 0x288d6c80, 0x278a3300, 0x2686a600, 0x25839680]),
  (7, [0x46c4ec00, 0x469b9100, 0x45efc280, 0x45b65980, 0x45875980, 0x44c48c80, 0x448d4380, 0x43c78c00, 0x43851800, 0x42a5bc80, 0x41c87280, 0x40f0ba80, 0x408f8700, 0x3fa9ed80, 0x3ec7bc80, 0x3de91200, 0x3d86fd80, 0x3c9b3600, 0x3bb12400, 0x3ac8a880, 0x39e19780, 0x38fbb400, 0x388b5900, 0x37991b00, 0x36a6ec00, 0x35b49180, 0x34c1cc80, 0x33ce5b00, 0x32d9fb80, 0x31e46d00, 0x30ed7480, 0x2ff4df00, 0x2efa8700, 0x2dfe5a80, 0x2d803400, 0x2c807980, 0x2b804d80, 0x2a805880, 0x2981ea80, 0x28879980, 0x27968500])]

theorem first_block_checked_middle0 : (lines 6 8 8 16 84 64 weights_middle0 ⟨228, 114, 134, 203⟩ ⟨576, 30, 54, 0, 0, 0, 0⟩) (cert1E firstLevel firstNumerals_middle0 [5] ⟨228, 114, 134, 203⟩ fun _ _ x => x.f) = true := by decide +kernel

theorem first_cover_sum_middle0 : partE firstLevel 11 firstNumerals_middle0 [5, 5, 5, 5, 5] 0 2 (16226892 * 2 ^ 1278) = true := by decide +kernel

theorem first_cover_checked_middle0 : cert2E firstLevel 11 firstNumerals_middle0 [5, 5, 5, 5, 5] (16226892 * 2 ^ 1278) (16226892 / 2 ^ 162) = true := by decide +kernel

theorem first_nearest_checked_middle0 : (lines 6 8 8 16 84 64 weights_middle0 ⟨399, 255, 140, 203⟩ ⟨576, 56, 143, 0, 0, 0, 0⟩) (cert3E firstLevel 13 11 ⟨399, 255, 140, 203⟩ ⟨189, 0, 254, 220, 440⟩ 16 189 nearCounts (540377 / 2 ^ 152)) = true := by decide +kernel

theorem second_block_checked_middle0 : linesE 6 8 16 84 64 weights_middle0 ⟨362, 290, 134, 221⟩ ⟨576, 42, 78, 32, 54, 166, 221⟩ (fun X e => cert1E secondLevel secondNumerals_middle0 [0, 2, 3, 4, 7] ⟨362, 290, 134, 221⟩ (InnerBlock.tail 16 ⟨362, 290, 134, 221⟩ 166 221
  0x38f3c00002104924c000030d5565c00004515d969b00051659c75e0005d969b8229c061975f8e5a406dd7e2968b0075f8a59eb000822927aee0008a59eabb1000967aadc800009eab70d00000a6cbf4000000b2fcb7000000bb2dc0000000c75e80000000d39000000000dfd000000000eff000000000f80000000000fc0000000000000000000000000000000000000000000000 e) X) = true := by decide +kernel

theorem second_cover_sum_middle0 : partE secondLevel 5 secondNumerals_middle0 [0, 2, 2, 3, 4, 7, 7] 0 8 (15013585 * 2 ^ 1283) = true := by decide +kernel

theorem second_cover_checked_middle0 : cert2E secondLevel 5 secondNumerals_middle0 [0, 2, 2, 3, 4, 7, 7] (15013585 * 2 ^ 1283) (15013585 / 2 ^ 157) = true := by decide +kernel

theorem second_nearest_checked_middle0 : (diag 6 8 16 84 64 weights_middle0 994 1024 576) (cert4 secondLevel 13 5 994 888 ⟨301, 0, 617, 260, 520⟩ (927515 / 2 ^ 158)) = true := by decide +kernel

end ShannonKEM.Slots.Level1
