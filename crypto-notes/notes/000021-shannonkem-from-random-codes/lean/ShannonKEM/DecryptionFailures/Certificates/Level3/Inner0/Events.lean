import ShannonKEM.DecryptionFailures.OneBlock.Numerals
import ShannonKEM.DecryptionFailures.NotCovered.Computation
import ShannonKEM.DecryptionFailures.OneBlock.Moments.Computation
import ShannonKEM.DecryptionFailures.Certificates.Level3.Levels
import ShannonKEM.DecryptionFailures.Certificates.Level3.Inner0.Weights
/-! The sums that bound the four failure events, evaluated for the keys of the inner class with a
total overlap from 0 to 3330. -/
namespace ShannonKEM.Slots.Level3
open ReedSolomon InnerBlock
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

noncomputable def firstNumerals_inner0 : ℕ → Nums := cutNums [0x3caf8500, 0x3bc52c00, 0x3ada7400, 0x39eee000, 0x3980fd00, 0x3889ae80] [0x3f931580, 0x3fc64680, 0x4084ec00, 0x40b14200, 0x40eb1a00, 0x419b1000, 0x41cb6d00, 0x4284b480, 0x42ac3000, 0x42de2e80] 5
  [(5, [0x48960e00, 0x488b3880, 0x47f95080, 0x47abd900, 0x46d5fe00, 0x46848280, 0x45a33600, 0x44c7eb80, 0x43f38800, 0x43938180])]

noncomputable def secondNumerals_inner0 : ℕ → Nums := cutNums [0x34f26f80, 0x31d66580, 0x3089ed80, 0x2ec12880, 0x2d8aad80, 0x2bc8d500, 0x2a95bf00, 0x28e74d00] [0x388aa900, 0x38c5ab00, 0x398c2900, 0x39c5b780, 0x3a8ab780, 0x3ac19b00, 0x3b866200, 0x3bb98b00, 0x3bfecb00, 0x3cadfe00, 0x3cec5380, 0x3d9f9d80, 0x3dd66a80, 0x3e8f3800, 0x3ebe4300, 0x3efb5900, 0x3fa51800, 0x3fd7a980, 0x408c1180, 0x40b4ea80, 0x40e85c00, 0x41945e80, 0x41bc6800, 0x41ede300, 0x42955480, 0x42ba6900, 0x42e76080, 0x438ec780, 0x43af3580, 0x43d5c800, 0x4481ae80, 0x449c7080, 0x44bba500, 0x44dfcd00, 0x4584b500, 0x459c7e80, 0x45b78200, 0x45d5fa00, 0x45f81c80, 0x468f0c00, 0x46a40800, 0x46bb0f80, 0x46d42800, 0x46ef5080, 0x47863f80, 0x4795d080, 0x47a64d80, 0x47b7a480, 0x47c9bf00, 0x47dc8180, 0x47efce00, 0x4881c180, 0x488bbd00, 0x4895c700] 4
  [(0, [0x45fb7f00, 0x45a3bb00, 0x44d43000, 0x4488d800, 0x43afaa80, 0x42e06b00, 0x428ea880, 0x41b47c00, 0x40e33780, 0x408e5180, 0x3fb16480, 0x3edbff80, 0x3e87ba80, 0x3da69f00, 0x3ccb7f00, 0x3bf73e80, 0x3b956b00, 0x3ab3a680, 0x39d6dc00, 0x38ff9a80, 0x38973a00, 0x37b1fc00, 0x36d05800, 0x35f28f00, 0x358c6d00, 0x34a1b380, 0x33b92c00, 0x32d2e080, 0x31eed000, 0x31867880, 0x30969600, 0x2fa7ae80, 0x2eb9aa80, 0x2dcc6a80, 0x2cdfc880, 0x2bf39800, 0x2b83d300, 0x2a8ddd80, 0x2997cd00, 0x28a18280, 0x27aadc00, 0x26b3ba00, 0x25bbfc00, 0x24c38380, 0x23ca3480, 0x22cff600, 0x21d4b300, 0x20d85b80, 0x1fdae580, 0x1edc4b80, 0x1ddc9280, 0x1cdbc780, 0x1bda0680, 0x1ad78400]),
  (3, [0x468d4b00, 0x45d5b900, 0x4591e200, 0x44c4a900, 0x44842780, 0x43b0fc00, 0x42ec0880, 0x429cd180, 0x41cf9900, 0x4188e200, 0x40b3cf00, 0x3feb4580, 0x3f995200, 0x3ec70d00, 0x3e80b800, 0x3da5ab80, 0x3cd46400, 0x3c87ae00, 0x3baccb00, 0x3adb6b00, 0x3a8af280, 0x39af9500, 0x38dd7880, 0x388b5100, 0x37af0900, 0x36dbe000, 0x368a2a80, 0x35add500, 0x34db1500, 0x348a5f80, 0x33aeef80, 0x32ddee00, 0x328d4e80, 0x31b4a780, 0x30e7b000, 0x3094e500, 0x2fc01500, 0x2ef84b80, 0x2ea09b80, 0x2dcfce00, 0x2d863380, 0x2cab1400, 0x2bd2a100, 0x2af24200, 0x29fdca00, 0x29828200, 0x28857b00, 0x2787c700, 0x26895e80, 0x258a3f80, 0x248a6c00, 0x2389ec80, 0x2288d300, 0x21874000]),
  (7, [0x47ae5b80, 0x478d9580, 0x46e76080, 0x46be9600, 0x469aa780, 0x45d26480, 0x45905400, 0x44c87900, 0x448bfa80, 0x43b94d00, 0x42f37600, 0x42a00580, 0x41d24d80, 0x418a1000, 0x40b4ff00, 0x3feccd00, 0x3f9a8880, 0x3ec92380, 0x3e828300, 0x3da8d580, 0x3cd99a80, 0x3c8bbe00, 0x3bb2e100, 0x3ae43700, 0x3a911c80, 0x39b7f700, 0x38e88980, 0x38929100, 0x37b84c80, 0x36e73c80, 0x3690ca00, 0x35b50880, 0x34e21300, 0x348d0a80, 0x33afe380, 0x32db4f00, 0x3288aa00, 0x31aa6580, 0x30d49780, 0x3084b800, 0x2fa5d900, 0x2ecf6880, 0x2e81c800, 0x2da27e80, 0x2ccb8000, 0x2bfed480, 0x2b9f7680, 0x2ac75c00, 0x29f8f080, 0x299b2d80, 0x28c11480, 0x27ef8a80, 0x27936c80, 0x26b26980])]

theorem first_block_checked_inner0 : (lines 6 8 8 16 112 64 weights_inner0 ⟨244, 130, 192, 279⟩ ⟨744, 32, 66, 0, 0, 0, 0⟩) (cert1E firstLevel firstNumerals_inner0 [5] ⟨244, 130, 192, 279⟩ fun _ _ x => x.f) = true := by decide +kernel

theorem first_cover_sum_inner0 : partE firstLevel 13 firstNumerals_inner0 [5, 5, 5, 5, 5] 0 4 (9080349 * 2 ^ 1597) = true := by decide +kernel

theorem first_cover_checked_inner0 : cert2E firstLevel 13 firstNumerals_inner0 [5, 5, 5, 5, 5] (9080349 * 2 ^ 1597) (9080349 / 2 ^ 227) = true := by decide +kernel

theorem first_nearest_checked_inner0 : (lines 6 8 8 16 112 64 weights_inner0 ⟨550, 317, 196, 279⟩ ⟨744, 56, 205, 0, 0, 0, 0⟩) (cert3E firstLevel 17 13 ⟨550, 317, 196, 279⟩ ⟨267, 0, 347, 320, 620⟩ 16 265 nearCounts (930775 / 2 ^ 229)) = true := by decide +kernel

theorem second_block_checked_inner0 : linesE 6 8 16 112 64 weights_inner0 ⟨340, 268, 192, 299⟩ ⟨744, 36, 90, 26, 44, 239, 299⟩ (fun X e => cert1E secondLevel secondNumerals_inner0 [0, 3, 7] ⟨340, 268, 192, 299⟩ (InnerBlock.tail 16 ⟨340, 268, 192, 299⟩ 239 299
  0x0 e) X) = true := by decide +kernel

theorem second_cover_sum_inner0 : partE secondLevel 6 secondNumerals_inner0 [0, 3, 3, 3, 7, 7, 7] 0 11 (14708933 * 2 ^ 1595) = true := by decide +kernel

theorem second_cover_checked_inner0 : cert2E secondLevel 6 secondNumerals_inner0 [0, 3, 3, 3, 7, 7, 7] (14708933 * 2 ^ 1595) (14708933 / 2 ^ 229) = true := by decide +kernel

theorem second_nearest_checked_inner0 : (diag 6 8 16 112 64 weights_inner0 1162 1532 744) (cert4 secondLevel 17 6 1162 1056 ⟨411, 0, 816, 440, 860⟩ (870390 / 2 ^ 218)) = true := by decide +kernel

end ShannonKEM.Slots.Level3
