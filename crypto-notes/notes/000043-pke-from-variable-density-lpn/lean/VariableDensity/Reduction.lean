import VariableDensity.Monotonicity
import VariableDensity.Reduction.Count
import VariableDensity.Reduction.Masks
import VariableDensity.Reduction.Padding
import VariableDensity.Statements

/-!
# The reduction (Section 4)

The label of a sample of `F` is already a sparse parity with rare noise, but of a row that is nearly all zeros. The reduction
makes new rows that look uniform.

It divides the short strings of the unknown key into blocks, and lists every guess for each block. A row has a table for each
step of a program and each guess for the block that this step visits. Every table is masked by values of `F` under keys of
the reduction. The first key of each guess is locked under that guess, and each table hands over the key of the next.

For a wrong guess the lock reveals nothing, so its tables look like coin flips. Along the right guesses the program opens the
locks, and its paths close up to a loop on which all masks cancel. That loop is the secret.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography

variable {γ L η : ℝ} {N w D h S : ℕ}

/-- **From the function to LPN,** at fixed parameters. The reduction loses a factor of about `N` in size and in advantage. -/
theorem lpn_from_function (p : Parameters γ N w D L) (pos : 0 < S)
    (pseudorandom : LooksRandom (unif (Strings w D)) F (.pure 0) (S + S * N) (2 ^ (-L)))
    (le_h : (N : ℝ) ^ γ ≤ h) (h_le : 2 * h ≤ N) (le_η : (N : ℝ) ^ (γ - 1 / 2) ≤ η) (η_le : η ≤ 1 / 2) :
    (sparseSecretLPN N h η S).DecisionHard S (2 * N * 2 ^ (-L)) := by
  -- Masks (4.1). The strings of at most `l` bits give a pseudorandom function with very little noise.
  obtain ⟨χ, rare, masks⟩ := long_strings_are_noise pseudorandom p.masks.2
  -- Locks (4.2). The short strings predict seven labels in eight, and they are divided into blocks.
  obtain ⟨χ₀, rare₀, short⟩ := long_strings_are_noise pseudorandom p.short.2
  have predicts : χ₀.mass 1 ≤ 1 / 8 := rare₀.trans <| by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact mod_cast p.short.1
  have blocks := short.in_blocks (Block := Fin (p.n + 1)) (g := p.g) (by simpa using p.blocks)
  -- The program (4.3 to 4.5). With a counter and two stacks, it opens the locks of the right guesses.
  obtain ⟨reader, finds⟩ := exists_reader p.rounds
  have locks := allLocks_good (w := w) (S' := S) blocks predicts finds
    (Nat.add_le_add_left (p.locks_cost.trans (Nat.le_mul_of_pos_left N pos)) S)
  -- The rows (4.6 and 4.7). They look both like samples of LPN and like uniform pairs.
  have rows := locks.someSecretIsHard masks p.weight_le_card (Nat.add_le_add_left (Nat.mul_le_mul_left S p.row_cost) S)
  -- The end of the proof (4.8). The length, the weight and the noise rate are raised to those that are wanted.
  have fits : Fintype.card p.Entry + h ≤ N := by have := p.length_le; omega
  exact Indist.mono (rows.lpn (Nat.cast_le.1 (p.weight_le.trans le_h)) fits ((p.noise_le rare).trans le_η) η_le) le_rfl
    p.advantage_le

/-- **Proposition 3.6.** -/
theorem reduction_to_lpn : ReductionToLPN := by
  intro γ γ_pos γ_lt N four w D L ⟨⟨le_w, w_le⟩, le_D, le_L, L_le⟩ pseudorandom h η le_h h_le le_η η_le
  obtain ⟨p⟩ := parameters_of_width γ_pos γ_lt four le_w w_le le_D L_le
  -- The factor `2 ^ (3 s) = N³` covers both losses.
  have large : (4 : ℝ) ≤ N := by exact_mod_cast four
  have advantage : 2 * N ≤ (2 : ℝ) ^ (3 * lg N) := by
    rw [Real.two_rpow_mul_logb (by linarith), show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    nlinarith only [large, mul_le_mul large large (by norm_num) (by linarith)]
  have gates : (1 + N : ℕ) ≤ (2 : ℝ) ^ (3 * lg N) := le_trans (by push_cast; linarith only [large]) advantage
  have fits := size_sub_mul_le (L := L) gates
  rw [mul_one_add] at fits
  refine Indist.mono (lpn_from_function p (one_le_size (sub_nonneg.2 le_L)) (pseudorandom.looksRandom.mono fits le_rfl)
    le_h h_le le_η η_le) le_rfl ?_
  grw [advantage, ← Real.rpow_add two_pos, neg_sub, sub_eq_add_neg]

end VariableDensity
