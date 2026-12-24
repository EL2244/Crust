import FunctionInversion.Reduction.Restriction
import FunctionInversion.Reduction.Popular

/-!
# From an inverter to shallow decision trees

Lemma 5.3: an inverter with little advice makes many functions admissible. After this lemma, the proof makes no mention
of inversion.
-/

noncomputable section
namespace FunctionInversion
open Finset

variable [Parameters] {M N S T : ℕ} {ε : ℝ}

/-- The restricted function has `⌊L N / (4 T)⌋` values, which is at least `L ^ 20`. -/
theorem restricted_size_large (le : M ≤ N) (long : L ^ 20 ≤ T) (short : L ^ 20 * T ≤ M) : L ^ 20 ≤ L * N / (4 * T) := by
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos four_pos ((pow_pos (NeZero.pos L) _).trans_le long)), mul_left_comm]
  exact Nat.mul_le_mul (le_trans (by norm_num) hundred_le_L) (short.trans le)

/-- **Lemma 5.3.** If an `(S, T)`-inverter has success probability `ε`, then there are decision trees of depth `L`, on
functions with `n = ⌊L N / (4 T)⌋` values and at most `2 n` points, for which a random function is admissible with
probability at least `η 2 ^ (-S - n / L)`. -/
theorem many_admissible [NeZero M] [NeZero N] {𝒜 : Law (Inverter M N S T)} (pos : 0 < ε) (hη : η = ε ^ 3 / 16)
    (le : M ≤ N) (ge : (N : ℝ) ≤ M / ε) (long : L ^ 20 ≤ T) (short : L ^ 20 * T ≤ M)
    (succeeds : ε ≤ success 𝒜 (randomFunction M N)) :
    ∃ _ : Setting, n = L * N / (4 * T) ∧ Fintype.card U ≤ 2 * n ∧
      η * 2 ^ (-(S + n / L) : ℝ) ≤ admissibleDensity := by
  -- Fix the coins. The inverter finds `ε² M / 2 ≥ 8 η N` points on average.
  obtain ⟨A, stops, finds⟩ := exists_inverter_finding pos le succeeds
  have enough : 8 * η * N ≤ ε ^ 2 * M / 2 := by
    rw [hη]
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ pos).1 ge) (sq_nonneg ε)]
  -- Step 1: restrict the function to the preimage of `n` values, and fix the advice.
  have fits : L * N / (4 * T) ≤ N := Nat.div_le_of_le_mul <| Nat.mul_le_mul_right N <|
    ((Nat.le_self_pow (by norm_num) L).trans long).trans (Nat.le_mul_of_pos_left T four_pos)
  obtain ⟨B, size, shallow⟩ := A.exists_shallowSearch stops le (restricted_size_large le long short) fits
    (Nat.mul_div_le _ _) (enough.trans finds)
  -- Steps 2 and 3: add the blocks, and delete the points of large degree.
  obtain ⟨ρ, admissible⟩ := B.exists_setting
  refine ⟨B.setting ρ, size, B.few_points, ?_⟩
  rw [Real.rpow_neg zero_le_two, mul_inv_le_iff₀' (by positivity), Real.rpow_add two_pos, Real.rpow_natCast, mul_assoc]
  exact shallow.trans (mul_le_mul_of_nonneg_left admissible (by positivity))

end FunctionInversion
