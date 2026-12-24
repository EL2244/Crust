import FunctionInversion.Verifier.Completeness

/-!
# Few functions are admissible

Proposition 5.2. A verifier goes through the rounds and counts meetings. Its count is small on a uniform function
(`blind_soundness`) and large in the real experiment (`completeness`), so the two experiments are far apart: each selected
point accounts for `13 log P` of their divergence. Describing the witness explains only about `10 log P` of that
(`real_divergence`), and the rest must be due to the rarity of admissible functions. The selection process supplies
`Ω(η (n / L) log P)` points (`many_selected`), so the total has two logarithms.

* `Verifier/Tests.lean` and `Rounds.lean`: the verifier.
* `Verifier/Soundness.lean`: Lemma 8.4.
* `Verifier/Experiments.lean`: the real and ideal experiments, and the cost of the witness.
* `Verifier/Close.lean`, `Overlap.lean` and `GoodRounds.lean`: Lemmas 8.1 to 8.3.
* `Verifier/HeavyPoints.lean` and `Completeness.lean`: Lemma 8.5.
-/

noncomputable section
namespace FunctionInversion
open Finset Real

variable [Parameters] [Setting]

/-- **One logarithm comes from the number of runs.** The process is expected to select `Ω(η (n / L) log P)` points. -/
theorem many_selected (some : 0 < admissibleDensity) : η * (n / L) * log P / 33 ≤ J roundCount := by
  -- Little is lost by rounding the number of trials down to a multiple of `k`.
  have rounding : n * (P : ℝ) ^ 5 * log P / (2 * L) < (roundCount + 1) * k :=
    (div_lt_iff₀ k_pos).1 (Nat.lt_floor_add_one _)
  have small : 33 * k ≤ n * (P : ℝ) ^ 5 * log P / (2 * L) := by
    rw [le_div_iff₀ (mul_pos two_pos L_pos)]
    calc 33 * k * (2 * L : ℝ) = 66 * k * L := by ring
      _ ≤ (L : ℝ) ^ 2 * 1 * 1 := by
        rw [mul_one, mul_one, sq]
        refine mul_le_mul_of_nonneg_right ?_ L_pos.le
        rw [cast_k, cast_L]
        exact mul_pow_le_pow (by norm_num) (by norm_num)
      _ ≤ n * (P : ℝ) ^ 5 * log P := by
        gcongr
        exacts [(pow_le_pow_right₀ one_le_L (by norm_num)).trans n_large, one_le_pow₀ one_le_P,
          by linarith [nine_le_log_P]]
  calc η * (n / L) * log P / 33 = 32 / 33 * (n * (P : ℝ) ^ 5 * log P / (2 * L)) * (η / (16 * (P : ℝ) ^ 5)) := by
        field_simp; ring
    _ ≤ roundCount * k * (η / (16 * (P : ℝ) ^ 5)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ J roundCount := le_J some _ le_rfl

/-- By soundness, the verifier's expected score in the real experiment is a lower bound on the divergence. -/
theorem score_le_divergence {r m : ℕ} {d : ℝ} (close : KLAtMost (real r) (ideal r) d) (extra : Fin m → Location) :
    𝐄 w ∼ real r, score (K extra w.1 w.2) (witnessSize w.2) ≤ d := by
  refine (ex_le_klDiv_add (c := 0) close.1 ?_).trans (by simpa using close.2)
  rw [ideal, Law.ex_prod', exp_zero]
  exact blind_soundness (fun _ _ => guess_short) extra r

/-- **The other comes from the meetings.** Each selected point accounts for nearly `3 log P` of `D`. -/
theorem each_point_counts (dense : NotTooRare) : (3 * log P - 2) * J roundCount ≤ D := by
  have := nine_le_log_P
  have sound := (unif (Fin m₀)).ex_le_const fun j => (Law.ex_comm _ _ _).trans_le <|
    (unif (Fin (m₀ + j) → Location)).ex_le_const (score_le_divergence (real_divergence dense.some roundCount))
  simp only [score, Law.ex_sub, Law.ex_const_mul, Law.ex_const] at sound
  rw [← J] at sound
  have complete := mul_le_mul_of_nonneg_left (completeness dense _ le_rfl) (by positivity : 0 ≤ 26 * log P)
  -- The zero entries of the witness cost little.
  have zeros : 2 * (roundCount * k) / (P : ℝ) ^ 6 ≤ J roundCount :=
    calc _ ≤ η * P * (roundCount * k) / 16 / (P : ℝ) ^ 6 := by
          rw [mul_div_right_comm (η * P)]; gcongr; linarith only [η_mul_P_large]
      _ = roundCount * k * (η / (16 * (P : ℝ) ^ 5)) := by field_simp
      _ ≤ J roundCount := le_J dense.some _ le_rfl
  have log_two : log 2 * J roundCount ≤ J roundCount :=
    mul_le_of_le_one_left (le_trans (by positivity) zeros) log_two_lt_one.le
  linarith only [sound, complete, zeros, log_two]

/-- **Proposition 5.2.** Whatever the trees are, few functions are admissible. -/
theorem few_admissible : admissibleDensity ≤ 2 ^ (-(η * (n / L) * logb 2 P ^ 2 / 24)) := by
  have := nine_le_log_P
  obtain none | some := le_or_gt admissibleDensity 0
  · exact none.trans (rpow_pos_of_pos two_pos _).le
  have rare : η * (n / L) * log P ^ 2 / 12 ≤ D := by
    obtain small | large := le_or_gt D (P * (n / L))
    · calc η * (n / L) * log P ^ 2 / 12 = 11 / 4 * log P * (η * (n / L) * log P / 33) := by ring
        _ ≤ (3 * log P - 2) * J roundCount :=
          mul_le_mul (by linarith) (many_selected some) (by positivity) (by linarith)
        _ ≤ D := each_point_counts ⟨some, small⟩
    · calc η * (n / L) * log P ^ 2 / 12 = η * (log P ^ 2 / 12) * (n / L) := by ring
        _ ≤ 1 * (P : ℝ) * (n / L) := by
          gcongr
          exacts [η_le_one, by linarith only [log_P_sq_le, mul_le_of_le_one_left P_pos.le η_le_one, P_pos]]
        _ ≤ D := by linarith only [large]
  -- Pass from nats to bits.
  rw [← exp_log some, rpow_def_of_pos two_pos, exp_le_exp, mul_neg, le_neg]
  calc log 2 * (η * (n / L) * logb 2 P ^ 2 / 24) = η * (n / L) * log P ^ 2 / (24 * log 2) := by rw [logb]; field_simp
    _ ≤ η * (n / L) * log P ^ 2 / 12 := by gcongr; linarith only [half_lt_log_two]
    _ ≤ D := rare

end FunctionInversion
