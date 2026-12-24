import ShannonKEM.DecryptionFailures.OneBlock.Numerals
import ShannonKEM.DecryptionFailures.NotCovered.Computation
import ShannonKEM.DecryptionFailures.OneBlock.Moments.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level3.Levels
import ShannonKEM.DecryptionFailures.Certificates.Level3.Middle0.Weights
/-! The sums that bound the four failure events, evaluated for the keys of the middle class with a
total overlap from 0 to 3740. -/
namespace ShannonKEM.Slots.Level3
open ReedSolomon InnerBlock
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

noncomputable def firstNumerals_middle0 : ℕ → Nums := cutNums [0x3cbdf880, 0x3bd5ff80, 0x3aedbd00, 0x3a825280, 0x398d1800, 0x3896f400] [0x3f9cb500, 0x3fd2ce00, 0x408d0880, 0x40bbb400, 0x40f87900, 0x41a39380, 0x41d63480, 0x428b7e00, 0x42b4af80, 0x42e8c300] 5
  [(3, [0x47c5b800, 0x46fa7800, 0x469dce80, 0x45c5c900, 0x44f68f80, 0x4498d900, 0x43bc7980, 0x42e72100, 0x428cf000, 0x41aaed80]),
  (5, [0x48945880, 0x48897b00, 0x47f66a00, 0x47aac080, 0x46d4dd00, 0x4683f580, 0x45a2b700, 0x44c78a80, 0x43f35980, 0x43939180])]

noncomputable def secondNumerals_middle0 : ℕ → Nums := cutNums [0x35864c80, 0x31f67f00, 0x309fc280, 0x2ee0b280, 0x2da16100, 0x2be75f80, 0x2aa9fd00, 0x2983ea80] [0x3898a280, 0x38d8fe80, 0x39997280, 0x39d7e280, 0x3a971100, 0x3ad24d00, 0x3b919a00, 0x3bc88900, 0x3c895b00, 0x3cbb2480, 0x3cfd9880, 0x3daae300, 0x3de50b80, 0x3e98a780, 0x3eca5d00, 0x3f856380, 0x3faedf80, 0x3fe3fb80, 0x4093c880, 0x40be8600, 0x40f44000, 0x419baf80, 0x41c55b00, 0x41f8c500, 0x429be880, 0x42c25180, 0x42f0d380, 0x43946400, 0x43b5d700, 0x43dd9180, 0x44863b00, 0x44a1b880, 0x44c1be80, 0x44e6ce80, 0x4588b580, 0x45a10b00, 0x45bca600, 0x45dbc280, 0x45fe9500, 0x4692a680, 0x46a80600, 0x46bf7700, 0x46d8fe00, 0x46f49980, 0x47892000, 0x4798ef00, 0x47a9ab80, 0x47bb4380, 0x47cda080, 0x47e0a680, 0x47f43700, 0x48841800, 0x488e3600, 0x48986280, 0x48a28900] 4
  [(0, [0x45fac500, 0x45a36e00, 0x44d40480, 0x4488e080, 0x43afe400, 0x42e0f000, 0x428f2300, 0x41b54680, 0x40e47300, 0x408f3d00, 0x3fb2b880, 0x3edde000, 0x3e890680, 0x3da86300, 0x3ccddc00, 0x3bfa5f00, 0x3b977600, 0x3ab64a00, 0x39da3c00, 0x3981f100, 0x3899e900, 0x37b55200, 0x36d47580, 0x35f79700, 0x358f7a00, 0x34a55f80, 0x33bd8e80, 0x32d81280, 0x31f4ec80, 0x318a0980, 0x309ab780, 0x2fac6f80, 0x2ebf1800, 0x2dd29100, 0x2ce6b480, 0x2bfb5300, 0x2b881c80, 0x2a929600, 0x299cf580, 0x28a71b00, 0x27b0e300, 0x26ba2b00, 0x25c2d180, 0x24cab580, 0x23d1b900, 0x22d7c100, 0x21dcb680, 0x20e08880, 0x1fe32a00, 0x1ee49600, 0x1de4cf00, 0x1ce3e180, 0x1be1e800, 0x1adf1400, 0x19dbbe80]),
  (3, [0x46896700, 0x45cffd00, 0x458e3000, 0x44bfc800, 0x4480ed80, 0x43acc280, 0x42e69180, 0x42993480, 0x41cad180, 0x4185b900, 0x40afa200, 0x3fe5c280, 0x3f95af80, 0x3ec24400, 0x3dfb2500, 0x3da1b980, 0x3ccf3d00, 0x3c844f80, 0x3ba86500, 0x3ad5ac80, 0x3a873380, 0x39aab280, 0x38d71a80, 0x38875700, 0x37a9e000, 0x36d52500, 0x3685c600, 0x35a81800, 0x34d39500, 0x34857900, 0x33a8bb80, 0x32d5cb00, 0x3287f800, 0x31ada680, 0x30deae00, 0x308f0280, 0x2fb85d80, 0x2eee6180, 0x2e9a1f80, 0x2dc77e80, 0x2d80ef00, 0x2ca4cf80, 0x2bcc2f00, 0x2aed7f00, 0x29fab280, 0x2980f400, 0x2883eb00, 0x27863380, 0x2687c600, 0x25889f80, 0x2488c180, 0x23883380, 0x22870580, 0x21855500, 0x20835680]),
  (7, [0x47a41d80, 0x47856800, 0x46da1180, 0x46b38280, 0x4691bb80, 0x45c71c00, 0x45890300, 0x44bed880, 0x4485a200, 0x43b11180, 0x42e87c00, 0x4298ac80, 0x41c87080, 0x41837000, 0x40ac1b00, 0x3fe0e400, 0x3f929380, 0x3ebe8b80, 0x3df6f880, 0x3d9f8e80, 0x3ccd6600, 0x3c83c400, 0x3ba88100, 0x3ad6cb00, 0x3a887880, 0x39ace680, 0x38da7000, 0x3889a080, 0x37ad0600, 0x36d91400, 0x3687f180, 0x35aa0800, 0x34d47380, 0x3484a480, 0x33a59480, 0x32cead80, 0x3280fb00, 0x31a11580, 0x30c95880, 0x2ffbe780, 0x2f9dbb80, 0x2ec5b600, 0x2df80300, 0x2d9ba380, 0x2cc36400, 0x2bf54480, 0x2b99d800, 0x2ac0ca80, 0x29f14980, 0x2996bd00, 0x28bbf300, 0x27e9b280, 0x27904680, 0x26af6200, 0x25cb9600])]

theorem first_block_checked_middle0 : (lines 6 8 8 16 112 64 weights_middle0 ⟨244, 130, 192, 279⟩ ⟨744, 32, 66, 0, 0, 0, 0⟩) (cert1E firstLevel firstNumerals_middle0 [3, 5] ⟨244, 130, 192, 279⟩ fun _ _ x => x.f) = true := by decide +kernel

theorem first_cover_sum_middle0 : partE firstLevel 13 firstNumerals_middle0 [3, 3, 3, 3, 5] 0 4 (11962131 * 2 ^ 1595) = true := by decide +kernel

theorem first_cover_checked_middle0 : cert2E firstLevel 13 firstNumerals_middle0 [3, 3, 3, 3, 5] (11962131 * 2 ^ 1595) (11962131 / 2 ^ 229) = true := by decide +kernel

theorem first_nearest_checked_middle0 : (lines 6 8 8 16 112 64 weights_middle0 ⟨550, 317, 196, 279⟩ ⟨744, 56, 205, 0, 0, 0, 0⟩) (cert3E firstLevel 17 13 ⟨550, 317, 196, 279⟩ ⟨267, 0, 346, 320, 620⟩ 16 265 nearCounts (674248 / 2 ^ 228)) = true := by decide +kernel

theorem second_block_checked_middle0 : linesE 6 8 16 112 64 weights_middle0 ⟨340, 268, 192, 299⟩ ⟨744, 36, 90, 26, 44, 239, 299⟩ (fun X e => cert1E secondLevel secondNumerals_middle0 [0, 3, 7] ⟨340, 268, 192, 299⟩ (InnerBlock.tail 16 ⟨340, 268, 192, 299⟩ 239 299
  0x0 e) X) = true := by decide +kernel

theorem second_cover_sum_middle0 : partE secondLevel 6 secondNumerals_middle0 [0, 3, 3, 3, 7, 7, 7] 0 11 (8809012 * 2 ^ 1597) = true := by decide +kernel

theorem second_cover_checked_middle0 : cert2E secondLevel 6 secondNumerals_middle0 [0, 3, 3, 3, 7, 7, 7] (8809012 * 2 ^ 1597) (8809012 / 2 ^ 227) = true := by decide +kernel

theorem second_nearest_checked_middle0 : (diag 6 8 16 112 64 weights_middle0 1162 1532 744) (cert4 secondLevel 17 6 1162 1056 ⟨411, 0, 814, 440, 860⟩ (929209 / 2 ^ 217)) = true := by decide +kernel

end ShannonKEM.Slots.Level3
