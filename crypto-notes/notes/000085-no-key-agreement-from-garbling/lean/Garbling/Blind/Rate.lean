import Garbling.Blind.Powers

/-!
# What the potential `Φ` is worth

In each programming step Eve runs the risk that the parties will make a query that she defers, and this risk is
proportional to the potential `Φ` before the decoupling step that precedes it. The loss that is still to come in an
epoch is therefore linear in `Φ`. Here is the coefficient, with the two inequalities that `Epoch` needs.
-/

noncomputable section
namespace Garbling.Blind

variable {σ : Setting}

/-- The price of a unit of potential when `j` programming steps may follow. Each of them turns potential into risk, and
each decoupling step multiplies the potential by `1 + n ^ (-3)`. -/
def Setting.rate (σ : Setting) (j : ℕ) : ℝ := 10 * σ.n / (σ.d ^ 2 * σ.ε₄) * (j * (1 + j * σ.inv 3))

namespace Setting.Tuned
variable (t : σ.Tuned) {j : ℕ}
include t

theorem scale_pos : 0 < (σ.d : ℝ) ^ 2 * σ.ε₄ := mul_pos (_root_.pow_pos (Nat.cast_pos.2 t.d_pos) 2) (t.inv_pos _)

theorem rate_nonneg (j : ℕ) : 0 ≤ σ.rate j := by
  have := t.inv_pos 3
  exact mul_nonneg (div_nonneg (by positivity) t.scale_pos.le) (by positivity)

theorem steps_le (le : j ≤ σ.n ^ 3) : j * σ.inv 3 ≤ 1 := by simpa [Setting.inv] using t.card_mul_inv le 3 0

/-- The rate for `j + 1` steps pays for the growth of the potential and for the risk of the first of them. -/
theorem rate_succ (le : j ≤ σ.n ^ 3) : σ.rate j * (1 + σ.inv 3) + 10 * σ.n / (σ.d ^ 2 * σ.ε₄) ≤ σ.rate (j + 1) := by
  rw [rate, rate, mul_assoc, ← mul_add_one]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) t.scale_pos.le)
  have pos := t.inv_pos 3
  push_cast
  linarith [mul_le_mul_of_nonneg_left (t.steps_le le) (mul_nonneg (Nat.cast_nonneg j) pos.le)]

/-- What one step adds to the potential is worth very little. -/
theorem rate_mul_drift (le : j ≤ σ.n ^ 3) : σ.rate j * σ.drift ≤ 20 * σ.inv 7 := by
  have steps := t.card_mul_inv le 11 8
  calc _ = 10 * σ.n * (j * σ.inv 11) * (1 + j * σ.inv 3) := by
        rw [rate, drift, mul_mul_mul_comm, div_mul_cancel₀ _ t.scale_pos.ne']; ring
    _ ≤ 10 * σ.n * σ.inv 8 * (1 + 1) := by
      have := t.inv_pos 3
      have := t.inv_pos 8
      gcongr; exact t.steps_le le
    _ = _ := by rw [← t.n_mul_inv 8 7]; ring

/-- The risk of a programming step, in terms of the potential `φ` before the decoupling step. -/
theorem risk_eq (φ : ℝ) :
    5 / (σ.d : ℝ) ^ 2 * (σ.n / σ.ε₄ * (2 * φ + σ.drift)) = 10 * σ.n / (σ.d ^ 2 * σ.ε₄) * φ + 5 * σ.inv 10 := by
  obtain ⟨d, ε⟩ := mul_ne_zero_iff.1 t.scale_pos.ne'
  have := Nat.cast_ne_zero (R := ℝ) |>.2 t.d_pos.ne'
  rw [← t.n_mul_inv 11 10, Setting.drift]; field_simp; ring

end Setting.Tuned

end Garbling.Blind
