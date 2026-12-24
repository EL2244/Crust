import ShannonKEM.DecryptionFailures.OneBlock.Numerals
import ShannonKEM.DecryptionFailures.NotCovered.Computation
import ShannonKEM.DecryptionFailures.OneBlock.Moments.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level1.Levels
import ShannonKEM.DecryptionFailures.Certificates.Level1.Inner1.Weights
/-! The sums that bound the four failure events, evaluated for the keys of the inner class with a
total overlap from 1780 to 1962. -/
namespace ShannonKEM.Slots.Level1
open ReedSolomon InnerBlock
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

noncomputable def firstNumerals_inner1 : ℕ → Nums := cutNums [0x40968b00, 0x3fb9c280, 0x3edfcb00, 0x3e84e380, 0x3d9b7b80, 0x3cb31200] [0x429e7f00, 0x42d15c00, 0x43894500, 0x43b2b080, 0x43e6e800, 0x44941880, 0x44bc9080, 0x44ee5080, 0x45957980] 4
  [(5, [0x47d4f080, 0x47b90980, 0x479d9b00, 0x46cc6500, 0x45edaa00, 0x45892300, 0x449d1100, 0x43b28880, 0x42c96900])]

noncomputable def secondNumerals_inner1 : ℕ → Nums := cutNums [0x39d8ae80, 0x37b3a680, 0x36868a80, 0x34c3c780, 0x338cae80, 0x31c2ec00, 0x2ffbc900, 0x2e981800] [0x3cac9b00, 0x3cf4e180, 0x3dac7180, 0x3df11700, 0x3ea74b00, 0x3ee67480, 0x3f9d8f00, 0x3fd5d700, 0x40900800, 0x40c09400, 0x40ff8f80, 0x41a84d00, 0x41dc0200, 0x428eb900, 0x42b7c780, 0x42eade80, 0x4394f400, 0x43bb8300, 0x43ea4800, 0x44914280, 0x44b2c880, 0x44da6680, 0x45846780, 0x459f5980, 0x45be5c80, 0x45e1bc80, 0x4684dd00, 0x469b4400, 0x46b42280, 0x46cf7e00, 0x46ed4f80, 0x4786c180, 0x4797fa80, 0x47aa3b80, 0x47bd6480, 0x47d15080, 0x47e5d380, 0x47fabe80, 0x4887ef00, 0x48927d80, 0x489cf000] 3
  [(0, [0x46884580, 0x45a8d100, 0x44cfbb00, 0x43fde300, 0x439a1700, 0x42b9c080, 0x41de5e80, 0x41842b80, 0x409c0280, 0x3fb6d780, 0x3ed4c080, 0x3df5c580, 0x3d8ced00, 0x3ca06e00, 0x3bb54880, 0x3acb5380, 0x39e25780, 0x38fa0f80, 0x38891580, 0x37952600, 0x36a10600, 0x35ac7f00, 0x34b75700, 0x33c15500, 0x32ca4100, 0x31d1e680, 0x30d81600, 0x2fdca800, 0x2edf7d00, 0x2de08100, 0x2cdfaa00, 0x2bdcfa80, 0x2ad88100, 0x29d25700, 0x28caa000, 0x27c18a00, 0x26b74a00, 0x25ac1c00, 0x24a04100, 0x23940200, 0x2287ae00]),
  (2, [0x46884580, 0x45a8d100, 0x44cfbb00, 0x43fde300, 0x439a1700, 0x42baa900, 0x41e8b180, 0x41900800, 0x40b0f900, 0x3fd7c100, 0x3f829780, 0x3e9cf880, 0x3dbb5500, 0x3cddf780, 0x3c828e00, 0x3b987680, 0x3ab0bf80, 0x39cb6500, 0x38e85380, 0x3883b280, 0x37943080, 0x36a57b80, 0x35b70e80, 0x34c8f380, 0x33dae600, 0x32ec9b00, 0x31fdc000, 0x31870000, 0x308e8180, 0x2f953b80, 0x2e9b0500, 0x2d9fba80, 0x2ca2eb00, 0x2ba4bf00, 0x2aa53b80, 0x29a45d80, 0x28a22a80, 0x279eb480, 0x269a1c80, 0x25949700, 0x248e6800]),
  (3, [0x46884580, 0x45ad3a80, 0x44eec680, 0x4497d000, 0x43bfb780, 0x42f07100, 0x4295bb00, 0x41b92f80, 0x40e36f80, 0x408aae00, 0x3fa7ed00, 0x3ec9e500, 0x3df0ff80, 0x3d8ecd80, 0x3ca80280, 0x3bc43a00, 0x3ae38000, 0x3a82e080, 0x39955f00, 0x38a93580, 0x37be3d80, 0x36d44400, 0x35eb0a00, 0x35812100, 0x348cca00, 0x33984e00, 0x32a37800, 0x31ae1100, 0x30b7df80, 0x2fc0ac00, 0x2ec80d00, 0x2dce0800, 0x2cd27700, 0x2bd53c00, 0x2ad64480, 0x29d58b80, 0x28d31b80, 0x27cf1280, 0x26c9ab00, 0x25c33c80, 0x24bc5e00]),
  (4, [0x46884580, 0x45bfa700, 0x458bb700, 0x44c62700, 0x44833000, 0x43a47d80, 0x42ccd100, 0x41fd3c80, 0x419b6880, 0x40bd6680, 0x3fe53180, 0x3f89b000, 0x3ea43f00, 0x3dc28480, 0x3ce4b280, 0x3c857680, 0x3b9aa080, 0x3ab1d380, 0x39cafb80, 0x38e5f700, 0x38814900, 0x37904300, 0x369fbe00, 0x35af8580, 0x34bf5380, 0x33cede80, 0x32ddeb00, 0x31ec2d80, 0x30f95b00, 0x30829400, 0x2f87a700, 0x2e8bc800, 0x2d8edb80, 0x2c90cf00, 0x2b919600, 0x2a913080, 0x298fa100, 0x288d0900, 0x2789b400, 0x26861a00, 0x25831780]),
  (7, [0x46cafe80, 0x46a0db80, 0x45f89180, 0x45bd7880, 0x458cfe00, 0x44cdab00, 0x44946480, 0x43d23b00, 0x438c5280, 0x42aeab80, 0x41d32d80, 0x40fd8180, 0x40971380, 0x3fb2c500, 0x3ed20280, 0x3df4e980, 0x3d8dc280, 0x3ca2e300, 0x3bb9c580, 0x3ad24900, 0x39ec3d00, 0x3983b100, 0x3891b280, 0x379ff400, 0x36ae3e00, 0x35bc5380, 0x34c9f280, 0x33d6d700, 0x32e2bc00, 0x31ed6000, 0x30f68600, 0x2ffdfa00, 0x2f81cb80, 0x2e83a700, 0x2d849800, 0x2c84c600, 0x2b848900, 0x2a849b80, 0x29866d80, 0x288cd880, 0x279d7c00])]

theorem first_block_checked_inner1 : (lines 6 8 8 16 84 64 weights_inner1 ⟨226, 112, 137, 203⟩ ⟨576, 30, 52, 0, 0, 0, 0⟩) (cert1E firstLevel firstNumerals_inner1 [5] ⟨226, 112, 137, 203⟩ fun _ _ x => x.f) = true := by decide +kernel

theorem first_cover_sum_inner1 : partE firstLevel 11 firstNumerals_inner1 [5, 5, 5, 5, 5] 0 2 (13178071 * 2 ^ 1276) = true := by decide +kernel

theorem first_cover_checked_inner1 : cert2E firstLevel 11 firstNumerals_inner1 [5, 5, 5, 5, 5] (13178071 * 2 ^ 1276) (13178071 / 2 ^ 164) = true := by decide +kernel

theorem first_nearest_checked_inner1 : (lines 6 8 8 16 84 64 weights_inner1 ⟨399, 255, 140, 203⟩ ⟨576, 56, 143, 0, 0, 0, 0⟩) (cert3E firstLevel 13 11 ⟨399, 255, 140, 203⟩ ⟨189, 0, 258, 220, 440⟩ 16 189 nearCounts (804707 / 2 ^ 155)) = true := by decide +kernel

theorem second_block_checked_inner1 : linesE 6 8 16 84 64 weights_inner1 ⟨362, 290, 137, 221⟩ ⟨576, 42, 78, 32, 54, 165, 221⟩ (fun X e => cert1E secondLevel secondNumerals_inner1 [0, 2, 3, 4, 7] ⟨362, 290, 137, 221⟩ (InnerBlock.tail 16 ⟨362, 290, 137, 221⟩ 165 221
  0xe38f3c00002104924c000030d5565c00004515d969b00051659c75e0005d969b8229c061975f8e5a406dd7e2968b0075f8a59eb000822927aee0008a59eabb1000927aadc800009eab30d00000a6cbf4000000b2fcb7000000bb2dc0000000c75e80000000d39000000000dfd000000000ebf000000000f80000000000fc0000000000000000000000000000000000000000000000 e) X) = true := by decide +kernel

theorem second_cover_sum_inner1 : partE secondLevel 5 secondNumerals_inner1 [0, 2, 2, 3, 4, 7, 7] 0 8 (13019102 * 2 ^ 1281) = true := by decide +kernel

theorem second_cover_checked_inner1 : cert2E secondLevel 5 secondNumerals_inner1 [0, 2, 2, 3, 4, 7, 7] (13019102 * 2 ^ 1281) (13019102 / 2 ^ 159) = true := by decide +kernel

theorem second_nearest_checked_inner1 : (diag 6 8 16 84 64 weights_inner1 994 1024 576) (cert4 secondLevel 13 5 994 888 ⟨301, 0, 627, 260, 520⟩ (697598 / 2 ^ 159)) = true := by decide +kernel

end ShannonKEM.Slots.Level1
