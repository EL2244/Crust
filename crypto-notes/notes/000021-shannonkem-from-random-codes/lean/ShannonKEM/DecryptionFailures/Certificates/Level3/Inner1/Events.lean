import ShannonKEM.DecryptionFailures.OneBlock.Numerals
import ShannonKEM.DecryptionFailures.NotCovered.Computation
import ShannonKEM.DecryptionFailures.OneBlock.Moments.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level3.Levels
import ShannonKEM.DecryptionFailures.Certificates.Level3.Inner1.Weights
/-! The sums that bound the four failure events, evaluated for the keys of the inner class with a
total overlap from 3330 to 3560. -/
namespace ShannonKEM.Slots.Level3
open ReedSolomon InnerBlock
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

noncomputable def firstNumerals_inner1 : ℕ → Nums := cutNums [0x3cad6700, 0x3bc32300, 0x3ad89180, 0x39ed3300, 0x39804780, 0x38891d00] [0x3f8fdf80, 0x3fc19b80, 0x40819180, 0x40ac7c80, 0x40e46080, 0x41965f00, 0x41c4f000, 0x42804200, 0x42a62400] 5
  [(3, [0x47c5b900, 0x46fa5c00, 0x469daa00, 0x45c58300, 0x44f61980, 0x44987d00, 0x43bbf000, 0x42e65b00, 0x428c6500]),
  (5, [0x4894bf80, 0x4889e700, 0x47f72580, 0x47aad700, 0x46d4df00, 0x4683e600, 0x45a28f80, 0x44c74080, 0x43f2e000])]

noncomputable def secondNumerals_inner1 : ℕ → Nums := cutNums [0x34f35500, 0x31db9080, 0x308dbe80, 0x2ec6be80, 0x2d8ecb80, 0x2bce5300, 0x2a99af00, 0x28e9f080] [0x388b0b80, 0x38c5e500, 0x398c1600, 0x39c54780, 0x3a8a2c80, 0x3ac08380, 0x3b856400, 0x3bb7d980, 0x3bfc0480, 0x3cabc980, 0x3ce8e880, 0x3d9d0500, 0x3dd28b00, 0x3e8c5f80, 0x3eba2300, 0x3ef57100, 0x3fa0ea80, 0x3fd1d000, 0x40880400, 0x40af5b80, 0x40e0cd00, 0x418f4780, 0x41b59b80, 0x41e4e280, 0x428f6b00, 0x42b2b600, 0x42dd6d00, 0x43886600, 0x43a71700, 0x43cb8700, 0x43f68280, 0x44947100, 0x44b1c400, 0x44d3af00, 0x44faa800, 0x45939280, 0x45accb80, 0x45c93380, 0x45e8fb80, 0x46862600, 0x4699a280, 0x46aefe00, 0x46c63e00, 0x46df6000, 0x46fa5a80, 0x478b8e80, 0x479ac680, 0x47aac480, 0x47bb7480, 0x47ccbd00, 0x47de8280, 0x47f0a600, 0x48818300, 0x488ac000] 4
  [(0, [0x45fafd80, 0x45a37d80, 0x44d3fd80, 0x4488ca00, 0x43afb000, 0x42e09080, 0x428ed300, 0x41b4c980, 0x40e3b680, 0x408eb300, 0x3fb1f500, 0x3edcce80, 0x3e884b80, 0x3da76600, 0x3ccc8b00, 0x3bf8a380, 0x3b965580, 0x3ab4d680, 0x39d86200, 0x3980c580, 0x38987200, 0x37b38100, 0x36d23980, 0x35f4dd00, 0x358dd380, 0x34a36480, 0x33bb3300, 0x32d54900, 0x31f1a780, 0x31882280, 0x30988500, 0x2fa9ea00, 0x2ebc3980, 0x2dcf5400, 0x2ce31300, 0x2bf74900, 0x2b85e180, 0x2a902400, 0x299a4d80, 0x28a43d00, 0x27add180, 0x26b6e900, 0x25bf6300, 0x24c72000, 0x23ce0300, 0x22d3f200, 0x21d8d780, 0x20dca200, 0x1fdf4700, 0x1ee0c100, 0x1de11300, 0x1ce04980, 0x1bde7f00, 0x1adbe580]),
  (3, [0x468b4100, 0x45d2bd00, 0x458ff500, 0x44c22400, 0x44828080, 0x43aedc00, 0x42e93e80, 0x429afd80, 0x41cd3280, 0x41874f80, 0x40b1c080, 0x3fe89580, 0x3f979180, 0x3ec4c600, 0x3dfe7b00, 0x3da3cc80, 0x3cd1f980, 0x3c861f00, 0x3baaca00, 0x3ad8d700, 0x3a894a80, 0x39ad7480, 0x38dabd80, 0x38899900, 0x37acd280, 0x36d90680, 0x36885380, 0x35ab7380, 0x34d7fe00, 0x34885e00, 0x33ac5880, 0x32da8a00, 0x328b1580, 0x31b1bb80, 0x30e3de00, 0x30926080, 0x2fbcc380, 0x2ef3f100, 0x2e9dbe00, 0x2dcc0e00, 0x2d83c800, 0x2ca83600, 0x2bcfbc00, 0x2af01200, 0x29fc3b00, 0x2981bf80, 0x2884be80, 0x27871100, 0x2688af80, 0x25899680, 0x2489c900, 0x23894d80, 0x22883500, 0x21869d80]),
  (7, [0x47aca780, 0x478c0c00, 0x46e48580, 0x46bbbe80, 0x46982700, 0x45cfc300, 0x458ee380, 0x44c6e480, 0x448b2300, 0x43b86d80, 0x42f27a80, 0x429f7580, 0x41d1a480, 0x4189aa80, 0x40b48280, 0x3fec3100, 0x3f9a2500, 0x3ec8a300, 0x3e822f80, 0x3da86780, 0x3cd91280, 0x3c8b6500, 0x3bb26c80, 0x3ae3a000, 0x3a90ba00, 0x39b77800, 0x38e7e680, 0x38922880, 0x37b7c800, 0x36e69400, 0x36905f80, 0x35b48300, 0x34e16c00, 0x348ca280, 0x33af6280, 0x32daaf80, 0x32884b80, 0x31a9f280, 0x30d40b00, 0x30846380, 0x2fa57300, 0x2eceef00, 0x2e818080, 0x2da22b00, 0x2ccb2000, 0x2bfe6780, 0x2b9f3b80, 0x2ac71c80, 0x29f8ae80, 0x299b0c80, 0x28c0f580, 0x27ef7a80, 0x27938c00, 0x26b2e800])]

theorem first_block_checked_inner1 : (lines 6 8 8 16 112 64 weights_inner1 ⟨244, 130, 192, 279⟩ ⟨744, 32, 66, 0, 0, 0, 0⟩) (cert1E firstLevel firstNumerals_inner1 [3, 5] ⟨244, 130, 192, 279⟩ fun _ _ x => x.f) = true := by decide +kernel

theorem first_cover_sum_inner1 : partE firstLevel 13 firstNumerals_inner1 [3, 3, 3, 3, 5] 0 4 (15096392 * 2 ^ 1594) = true := by decide +kernel

theorem first_cover_checked_inner1 : cert2E firstLevel 13 firstNumerals_inner1 [3, 3, 3, 3, 5] (15096392 * 2 ^ 1594) (15096392 / 2 ^ 230) = true := by decide +kernel

theorem first_nearest_checked_inner1 : (lines 6 8 8 16 112 64 weights_inner1 ⟨550, 317, 196, 279⟩ ⟨744, 56, 205, 0, 0, 0, 0⟩) (cert3E firstLevel 17 13 ⟨550, 317, 196, 279⟩ ⟨267, 0, 350, 320, 620⟩ 16 265 nearCounts (948051 / 2 ^ 229)) = true := by decide +kernel

theorem second_block_checked_inner1 : linesE 6 8 16 112 64 weights_inner1 ⟨340, 268, 192, 299⟩ ⟨744, 36, 90, 26, 44, 239, 299⟩ (fun X e => cert1E secondLevel secondNumerals_inner1 [0, 3, 7] ⟨340, 268, 192, 299⟩ (InnerBlock.tail 16 ⟨340, 268, 192, 299⟩ 239 299
  0x0 e) X) = true := by decide +kernel

theorem second_cover_sum_inner1 : partE secondLevel 6 secondNumerals_inner1 [0, 3, 3, 3, 7, 7, 7] 0 11 (14891206 * 2 ^ 1595) = true := by decide +kernel

theorem second_cover_checked_inner1 : cert2E secondLevel 6 secondNumerals_inner1 [0, 3, 3, 3, 7, 7, 7] (14891206 * 2 ^ 1595) (14891206 / 2 ^ 229) = true := by decide +kernel

theorem second_nearest_checked_inner1 : (diag 6 8 16 112 64 weights_inner1 1162 1532 744) (cert4 secondLevel 17 6 1162 1056 ⟨411, 0, 825, 440, 860⟩ (898693 / 2 ^ 218)) = true := by decide +kernel

end ShannonKEM.Slots.Level3
