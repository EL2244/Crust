import CliqueToHypergraph.Signs.Basic
import Shared.Probability.Concentration.SubGaussian

/-!
# Clipping a concentrated number costs almost nothing
-/

noncomputable section

namespace CliqueToHypergraph

private theorem clip_sub_sq_le_exp (x : ℝ) {m l : ℝ} (hm : |m| ≤ 1 / 2) (hl : 2 ≤ l) :
    (clip x - x) ^ 2 ≤ (Real.exp (l * (x - m)) + Real.exp (-l * (x - m))) * Real.exp (-l / 2) := by
  have sq_le {d z : ℝ} (hd : 0 ≤ d) (le : d ≤ z) : d ^ 2 ≤ Real.exp (l * z) :=
    calc d ^ 2 ≤ Real.exp d ^ 2 := pow_le_pow_left₀ hd (by linarith [Real.add_one_le_exp d]) 2
      _ = Real.exp (2 * d) := by rw [two_mul, Real.exp_add, pow_two]
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul hl le hd (by linarith))
  obtain ⟨_, _⟩ := abs_le.1 hm
  rw [add_mul, ← Real.exp_add, ← Real.exp_add, show l * (x - m) + -l / 2 = l * (x - m - 1 / 2) by ring,
    show -l * (x - m) + -l / 2 = l * (m - x - 1 / 2) by ring]
  rcases clip_cases x with ⟨_, e⟩ | ⟨-, e⟩ | ⟨_, e⟩ <;> rw [e]
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (sq_le (by linarith) (by linarith))
  · rw [sub_self, zero_pow two_ne_zero]; positivity
  · rw [← neg_sq]; exact le_add_of_le_of_nonneg (sq_le (by linarith) (by linarith)) (Real.exp_pos _).le

/-- A sub-Gaussian number of width `α`, centered in `[-1/2, 1/2]`, is hardly ever clipped. -/
theorem ex_clip_sub_sq_le {Ω : Type*} {μ : Law Ω} {X : Ω → ℝ} {α : ℝ} (pos : 0 < α) (small : α ≤ 1 / 100)
    (narrow : μ.SubGaussian X (α ^ 2)) (centered : |μ.ex X| ≤ 1 / 2) :
    (μ.ex fun ω => (clip (X ω) - X ω) ^ 2) ≤ Real.exp (-1 / α) ^ 2 := by
  have large : 100 ≤ 1 / α := (le_div_iff₀ pos).2 (by linarith)
  have exponent : α ^ 2 * (6 / α) ^ 2 / 2 = 18 := by field_simp; norm_num
  have up := narrow (6 / α)
  have down := narrow (-(6 / α))
  rw [neg_sq] at down
  rw [exponent] at up down
  refine (μ.ex_mono fun ω => clip_sub_sq_le_exp (X ω) centered (l := 6 / α)
    ((le_div_iff₀ pos).2 (by linarith))).trans ?_
  rw [μ.ex_mul_const, μ.ex_add]
  calc _ ≤ Real.exp 1 * Real.exp 18 * Real.exp (-(6 / α) / 2) :=
        mul_le_mul_of_nonneg_right ((add_le_add up down).trans <| by
          rw [← two_mul]; gcongr; linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ ≤ _ := by
        rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        simp only [div_eq_mul_inv] at large ⊢
        linarith

/-- So clipping hardly changes its mean. -/
theorem abs_ex_clip_sub_le {Ω : Type*} {μ : Law Ω} {X : Ω → ℝ} {α : ℝ} (pos : 0 < α) (small : α ≤ 1 / 100)
    (narrow : μ.SubGaussian X (α ^ 2)) (centered : |μ.ex X| ≤ 1 / 2) :
    |(μ.ex fun ω => clip (X ω)) - μ.ex X| ≤ Real.exp (-1 / α) := by
  rw [← μ.ex_sub]
  exact abs_le.2 (abs_le_of_sq_le_sq' ((μ.ex_sq_le _).trans (ex_clip_sub_sq_le pos small narrow centered))
    (Real.exp_pos _).le)

end CliqueToHypergraph
