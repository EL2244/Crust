import ShannonKEM.DecryptionFailures.OneBlock.Numerals
import ShannonKEM.DecryptionFailures.NotCovered.Computation
import ShannonKEM.DecryptionFailures.OneBlock.Moments.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level1.Levels
import ShannonKEM.DecryptionFailures.Certificates.Level1.Inner0.Weights
/-! The sums that bound the four failure events, evaluated for the keys of the inner class with a
total overlap from 0 to 1780. -/
namespace ShannonKEM.Slots.Level1
open ReedSolomon InnerBlock
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

noncomputable def firstNumerals_inner0 : ℕ → Nums := cutNums [0x4098d780, 0x3fbc3180, 0x3ee21a80, 0x3e85e900, 0x3d9c4780, 0x3cb38a80] [0x42a30400, 0x42d7d200, 0x438dd200, 0x43b90500, 0x43ef9980, 0x4499fe00, 0x44c47980, 0x44f8ce80, 0x459c5c00] 4
  [(4, [0x47cd5180, 0x47a93b00, 0x46ca1400, 0x45ec8180, 0x45895e00, 0x449e5f00, 0x43b53580, 0x42cdc680, 0x41e7ec80]),
  (5, [0x47d72900, 0x47bb2d00, 0x479f6980, 0x46cddc80, 0x45ef2280, 0x4589d980, 0x449dba00, 0x43b31a80, 0x42c9da80])]

noncomputable def secondNumerals_inner0 : ℕ → Nums := cutNums [0x39d75d80, 0x37af4d00, 0x36827880, 0x34bccc80, 0x3386f480, 0x31ba1980, 0x2fef3600, 0x2e8fd480] [0x3cac8c80, 0x3cf56b00, 0x3dad4280, 0x3df2d880, 0x3ea8f080, 0x3ee95100, 0x3f9feb80, 0x3fd99880, 0x4092ef00, 0x40c4f400, 0x41830300, 0x41acfd00, 0x41e2b180, 0x42936b00, 0x42be4900, 0x42f3c300, 0x439af480, 0x43c38480, 0x43f4d580, 0x44982380, 0x44bba680, 0x44e5b680, 0x458b8b80, 0x45a84600, 0x45c96680, 0x45ef4280, 0x468d1180, 0x46a52080, 0x46bfe000, 0x46dd5800, 0x46fd8180, 0x47902400, 0x47a2c280, 0x47b68300, 0x47cb4300, 0x47e0da00, 0x47f71780, 0x4886e400, 0x48925900, 0x489dcd00, 0x48a92300] 3
  [(0, [0x4688ec00, 0x45a98280, 0x44d07100, 0x43fe9500, 0x439a6800, 0x42ba0200, 0x41de8600, 0x41842c00, 0x409be780, 0x3fb69780, 0x3ed45080, 0x3df51780, 0x3d8c7000, 0x3c9fc200, 0x3bb46580, 0x3aca2f00, 0x39e0e780, 0x38f84a00, 0x38880280, 0x3793de80, 0x369f8500, 0x35aac080, 0x34b55880, 0x33bf1480, 0x32c7bd00, 0x31cf1f80, 0x30d50d80, 0x2fd96180, 0x2edbfd00, 0x2ddcce00, 0x2cdbcb00, 0x2bd8f900, 0x2ad46600, 0x29ce2c80, 0x28c67100, 0x27bd6100, 0x26b33200, 0x25a81f00, 0x249c6a00, 0x23905a00, 0x22843f80]),
  (2, [0x4688ec00, 0x45a98280, 0x44d07100, 0x43fe9500, 0x439a6800, 0x42bc7c80, 0x41eae700, 0x41915b00, 0x40b28d80, 0x3fd99c00, 0x3f83ab80, 0x3e9e3500, 0x3dbcbc80, 0x3cdf8a80, 0x3c836d00, 0x3b996980, 0x3ab1c480, 0x39cc7880, 0x38e97080, 0x38844300, 0x3794be80, 0x36a60380, 0x35b79180, 0x34c96600, 0x33db4280, 0x32ecdb00, 0x31fddd00, 0x3186f980, 0x308e6400, 0x2f950380, 0x2e9ab100, 0x2d9f4880, 0x2ca26400, 0x2ba41980, 0x2aa47880, 0x29a37e80, 0x28a13280, 0x279da780, 0x26990100, 0x25937600, 0x248d5d00]),
  (3, [0x4688ec00, 0x45af1780, 0x44f24600, 0x449a0100, 0x43c27100, 0x42f3cd00, 0x4297c900, 0x41bbad00, 0x40e66d80, 0x408c7680, 0x3faa0780, 0x3ecc5a80, 0x3df3d880, 0x3d906f80, 0x3ca9dd80, 0x3bc64f80, 0x3ae5d100, 0x3a842800, 0x3996c380, 0x38aab480, 0x37bfd400, 0x36d5ee00, 0x35ecc200, 0x35820100, 0x348da980, 0x33992980, 0x32a44b80, 0x31aed700, 0x30b89400, 0x2fc14b80, 0x2ec89480, 0x2dce7180, 0x2cd2bf80, 0x2bd56180, 0x2ad64680, 0x29d56a00, 0x28d2d900, 0x27ceb480, 0x26c93c80, 0x25c2d500, 0x24bc1e00]),
  (4, [0x4688ec00, 0x45c21a80, 0x458d8a80, 0x44c91d00, 0x44859c00, 0x43a77d00, 0x42d08080, 0x4280dd80, 0x419e1f80, 0x40c0a800, 0x3fe91080, 0x3f8bf800, 0x3ea6e980, 0x3dc59b00, 0x3ce83e80, 0x3c877b00, 0x3b9ce700, 0x3ab45d80, 0x39cdcb00, 0x38e90a80, 0x3882f400, 0x37920d00, 0x36a1a480, 0x35b18400, 0x34c16700, 0x33d0ff80, 0x32e01380, 0x31ee5700, 0x30fb7d00, 0x30839d80, 0x2f88a580, 0x2e8cb780, 0x2d8fb980, 0x2c919880, 0x2b924980, 0x2a91cd00, 0x29902980, 0x288d8200, 0x278a2a00, 0x2686a580, 0x2583ea00]),
  (7, [0x46ce8200, 0x46a3fd80, 0x45fdf900, 0x45c20680, 0x4590a380, 0x44d35b00, 0x4498c400, 0x43d8b580, 0x4390a980, 0x42b3fd00, 0x41d98c00, 0x41828a00, 0x409b8a00, 0x3fb7fe80, 0x3ed81380, 0x3dfbe600, 0x3d91bf80, 0x3ca76880, 0x3bbeda00, 0x3ad7f200, 0x39f27e00, 0x39871d80, 0x38956b00, 0x37a3f580, 0x36b28400, 0x35c0d880, 0x34ceaf00, 0x33dbc280, 0x32e7cc80, 0x31f28a80, 0x30fbbf00, 0x30819b00, 0x2f846680, 0x2e863b00, 0x2d872600, 0x2c875400, 0x2b872b80, 0x2a878000, 0x2989f480, 0x2891c780, 0x27a56080])]

theorem first_block_checked_inner0 : (lines 6 8 8 16 84 64 weights_inner0 ⟨226, 112, 137, 203⟩ ⟨576, 30, 52, 0, 0, 0, 0⟩) (cert1E firstLevel firstNumerals_inner0 [4, 5] ⟨226, 112, 137, 203⟩ fun _ _ x => x.f) = true := by decide +kernel

theorem first_cover_sum_inner0 : partE firstLevel 11 firstNumerals_inner0 [4, 4, 4, 4, 4] 0 2 (10938246 * 2 ^ 1276) = true := by decide +kernel

theorem first_cover_checked_inner0 : cert2E firstLevel 11 firstNumerals_inner0 [4, 4, 4, 4, 4] (10938246 * 2 ^ 1276) (10938246 / 2 ^ 164) = true := by decide +kernel

theorem first_nearest_checked_inner0 : (lines 6 8 8 16 84 64 weights_inner0 ⟨399, 255, 140, 203⟩ ⟨576, 56, 143, 0, 0, 0, 0⟩) (cert3E firstLevel 13 11 ⟨399, 255, 140, 203⟩ ⟨189, 0, 255, 220, 440⟩ 16 189 nearCounts (861127 / 2 ^ 155)) = true := by decide +kernel

theorem second_block_checked_inner0 : linesE 6 8 16 84 64 weights_inner0 ⟨362, 290, 137, 221⟩ ⟨576, 42, 78, 32, 54, 165, 221⟩ (fun X e => cert1E secondLevel secondNumerals_inner0 [0, 2, 3, 4, 7] ⟨362, 290, 137, 221⟩ (InnerBlock.tail 16 ⟨362, 290, 137, 221⟩ 165 221
  0xb2c000000e38f3c00002104924c000030d5565d70004515d969b00051659c75e0005d969b8229c061975f8e5a406dd7e2968b0075f8a59eb000822927aee0008a59eabb1000927aadc800009eab30d00000a6cbf4000000b2fcb7000000bb2dc0000000c75e80000000d39000000000dfd000000000ebf000000000f80000000000fc0000000000000000000000000000000000000000000000 e) X) = true := by decide +kernel

theorem second_cover_sum_inner0 : partE secondLevel 5 secondNumerals_inner0 [0, 2, 2, 3, 4, 7, 7] 0 8 (12046358 * 2 ^ 1281) = true := by decide +kernel

theorem second_cover_checked_inner0 : cert2E secondLevel 5 secondNumerals_inner0 [0, 2, 2, 3, 4, 7, 7] (12046358 * 2 ^ 1281) (12046358 / 2 ^ 159) = true := by decide +kernel

theorem second_nearest_checked_inner0 : (diag 6 8 16 84 64 weights_inner0 994 1024 576) (cert4 secondLevel 13 5 994 888 ⟨301, 0, 619, 260, 520⟩ (647957 / 2 ^ 159)) = true := by decide +kernel

end ShannonKEM.Slots.Level1
