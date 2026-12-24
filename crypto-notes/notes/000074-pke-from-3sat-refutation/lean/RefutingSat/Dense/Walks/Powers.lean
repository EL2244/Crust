import RefutingSat.Dense.System

/-!
# Powers of `1 / Λ`

All errors are measured by powers of `1 / Λ`. We are generous with the exponents, and spend one power on any constant.
-/

noncomputable section
namespace RefutingSat.Dense.Walks

def tiny (Λ k : ℕ) : ℝ := 1 / Λ ^ k

theorem tolerance_eq (Λ : ℕ) : tolerance Λ = tiny Λ 40 := rfl

theorem tiny_zero (Λ : ℕ) : tiny Λ 0 = 1 := by simp [tiny]

/-- `Λ` exceeds all the constants of the proof. -/
def Large (Λ : ℕ) : Prop := 100000000 ≤ Λ

namespace Large
variable {Λ : ℕ} (h : Large Λ) {x c : ℝ}
include h

theorem cast : (100000000 : ℝ) ≤ Λ := by exact_mod_cast (show 100000000 ≤ Λ from h)

theorem pos : (0 : ℝ) < Λ := by linarith [h.cast]

theorem tiny_pos (k : ℕ) : 0 < tiny Λ k := one_div_pos.2 (pow_pos h.pos k)

theorem pow_mul_tiny (a b k : ℕ) (sum : a + b = k := by omega) : Λ ^ a * tiny Λ k = tiny Λ b := by
  have := h.pos
  rw [tiny, tiny, ← sum, pow_add]
  field_simp

theorem pow_mul_le (a b : ℕ) {k : ℕ} (le : x ≤ c * tiny Λ k) (sum : a + b = k := by omega) :
    Λ ^ a * x ≤ c * tiny Λ b := by
  rw [← h.pow_mul_tiny a b k sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left le (pow_pos h.pos a).le

theorem mul_le (b : ℕ) {k : ℕ} (le : x ≤ c * tiny Λ k) (sum : 1 + b = k := by omega) : Λ * x ≤ c * tiny Λ b := by
  simpa using h.pow_mul_le 1 b le sum

/-- A higher power is smaller by more than any constant that we meet. -/
theorem gap (i j : ℕ) (lt : i < j := by omega) : 100000000 * tiny Λ j ≤ tiny Λ i := by
  rw [← h.pow_mul_tiny (j - i) i j]
  exact mul_le_mul_of_nonneg_right (h.cast.trans (le_self_pow₀ (by linarith [h.cast]) (by omega))) (h.tiny_pos j).le

theorem small (j : ℕ) (lt : 0 < j := by omega) : 100000000 * tiny Λ j ≤ 1 := by simpa [tiny] using h.gap 0 j lt

/-- Markov's inequality. -/
theorem markov {α : Type} (μ : Law α) {φ : α → ℝ} (nonneg : ∀ a, 0 ≤ φ a) (i j : ℕ) {k : ℕ}
    (le : μ.ex φ ≤ c * tiny Λ k) (sum : i + j = k := by omega) : μ.pr (tiny Λ i < φ ·) ≤ c * tiny Λ j := by
  refine (μ.pr_gt_le nonneg (h.tiny_pos i)).trans (le_trans (le_of_eq ?_) (h.pow_mul_le i j le sum))
  rw [tiny, one_div, div_inv_eq_mul, mul_comm]

end Large

end RefutingSat.Dense.Walks
