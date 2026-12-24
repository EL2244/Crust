import OneHardCode.Statements
import OneHardCode.GivenCode
import OneHardCode.Pads.Main
import OneHardCode.MinRank.Hard
import OneHardCode.Stretch.Main
import OneHardCode.Key.ShortKeys
import OneHardCode.Ring.Main
import OneHardCode.Blocks.FromPlantedLists
import OneHardCode.MoreChecks
import OneHardCode.ToBits
import OneHardCode.RandomCodes
import OneHardCode.WorstCase
import PlainMinRank.Generator
import Shared.Cryptography.Noise.Encryption

/-!
# The four steps, and the theorems

`CodeFamily C` is the given code, indexed by its bits of security. Each step turns one kind of hardness into the next:

    the given code  →  MinRank  →  some random code in blocks  →  the same with many more rows  →  LPN and decoding
-/

namespace OneHardCode
open Cryptography Filter

variable {C : ℕ}

/-- **Step 1: MinRank is hard.** The given code provides pads with noise of low rank (`Pads`), a generator with a very short seed,
and a hinting circuit (`Hinting`). A theorem of the note on plain MinRank turns these into the hardness of uniform instances. -/
theorem CodeFamily.minRankIsHard (code : CodeFamily C) : MinRankIsHard :=
  OneHardCode.minRankIsHard PlainMinRank.generator_replaces_planted_systems code.masks (matrixPads code.masks)

/-- **Step 2: some random code is hard.** -/
theorem CodeFamily.someBlocksAreHard (code : CodeFamily C) (minRank : MinRankIsHard) : ∃ μ, BlocksAreHard μ :=
  -- Stretch the given code into a much longer one with very few errors (`Stretch`).
  have long : LongCodes := longCodes code.masks minRank
  have pads : SparsePads := sparsePads minRank long
  -- The lucky guess of Prange's attack is a very short key (`Key`).
  have keys : ShortKeys := shortKeys code
  -- A chain of pads closes into a ring for the holder of the key (`Ring`). Garbling makes this relation look planted.
  have planted : PlantedLists := plantedLists minRank long pads keys
  -- The entries of the list are the blocks of a parity-check matrix (`Blocks`).
  planted.blocksAreHard

/-- Steps 1 and 2 give a hard random code with very few rows. **Step 3** (`MoreChecks`) adds rows, and **Step 4** (`ToBits`) passes
from errors in blocks to errors in single bits. -/
theorem CodeFamily.randomCodesAreHard (code : CodeFamily C) : RandomCodesAreHard :=
  have step₁ : MinRankIsHard := code.minRankIsHard
  have step₂ : ∃ μ, BlocksAreHard μ := code.someBlocksAreHard step₁
  have step₃ : ∀ μ > 1, BlocksAreHard μ := more_checks code step₁ step₂
  have step₄ (φ : ℝ) : 0 < φ → φ < 1 → DecisionLPN Polynomially fun k => (k : ℝ) ^ (-φ) := lpn_of_blocks step₃
  randomCodesAreHard_of_lpn step₄

/-! ## The results -/

/-- **Theorem 7.3.** -/
theorem sampled_errors_suffice : SampledErrorsSuffice := fun _ _ _ _ _ a0 a1 c0 lengths =>
  let ⟨_, code⟩ := codeFamily_of_lengths a0 a1 c0 lengths
  code.randomCodesAreHard

/-- Errors that are independent of the matrix are a special case. -/
theorem some_lengths_suffice : SomeLengthsSuffice := fun a c c' B a0 a1 c0 lengths => by
  refine sampled_errors_suffice a c c' 3 B a0 a1 c0 ?_
  filter_upwards [lengths, eventually_ge_atTop ⌈c⌉₊] with N ⟨N', long, short, code⟩ large
  exact ⟨N', long, short, code.sampled (Nat.ceil_le.1 (large.trans long))⟩

/-- **Theorem 1.1.** -/
theorem one_hard_code_suffices : OneHardCodeSuffices := fun a a0 a1 ⟨c, c', c0, codes⟩ =>
  some_lengths_suffice a c c' 1 a0 a1 c0 (codes.mono fun N code => ⟨N, le_rfl, (one_mul N).ge, code⟩)

/-- **Corollary 7.4.** -/
theorem fewer_errors : FewerErrors := fun a c a0 a1 c0 search => by
  have hard := one_hard_code_suffices a a0 a1 (veryHardCode_of_random a0 a1 c0 search)
  refine ⟨hard, fun δ δ0 j => (decoding_of_all_rates hard.lpn one_half_lt_one δ0 j).mono fun n h t => h _ t ?_⟩
  linarith [(Nat.cast_div_le : ((n / 2 : ℕ) : ℝ) ≤ n / 2)]

/-- **Theorem 1.2.** -/
theorem worst_case_code_suffices : WorstCaseCodeSuffices := fun a _ _ _ a0 a1 γ0 c0 worst =>
  have code := veryHardCode_of_worstCase a0 a1 γ0 c0 worst
  ⟨code, one_hard_code_suffices a a0 a1 code⟩

/-- Alekhnovich's scheme needs LPN with the noise rate `1 / √k`. -/
theorem encryption_from_one_hard_code : EncryptionFromOneHardCode := fun a a0 a1 code => by
  refine ((one_hard_code_suffices a a0 a1 code).lpn (1 / 2) one_half_pos one_half_lt_one).encryptionExists (C := 1) ?_
  filter_upwards [eventually_gt_atTop 0] with k pos
  have square : ((k : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = (k : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul k.cast_nonneg, ← Real.rpow_neg_one]
    norm_num
  rw [square, mul_inv_cancel₀ (by positivity)]

end OneHardCode
