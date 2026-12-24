import CliqueToHypergraph.Statements
import Shared.LinearAlgebra.Logb

/-!
# The range of the reduction
-/

noncomputable section

namespace CliqueToHypergraph

open Finset

/-- The factor by which the signal fades on its way up the ladder. -/
def fading (K : ℕ) (α : ℝ) : ℝ := (2 : ℝ) ^ (-(K * lg (1 / α) ^ 2))

/-- A graph on `N` vertices has room for many parts of size `n`, and a clique of size `κ` has on average at least
`2 α √n` vertices in each. The number `α` is small, and `n` is far larger than `1 / α`. -/
structure Sizes (K : ℕ) (α : ℝ) (n N κ : ℕ) : Prop where
  pos : 0 < α
  small : K * α ≤ 1
  large : 1 ≤ fading K α * n
  room : n ≤ √α * N
  dense : 2 * α * √n ≤ κ * n / N
  sparse : κ ≤ 2 * √n

variable {K K' n N κ : ℕ} {α : ℝ}

theorem fading_pos (K : ℕ) (α : ℝ) : 0 < fading K α := Real.rpow_pos_of_pos two_pos _

theorem fading_add (K K' : ℕ) (α : ℝ) : fading (K + K') α = fading K α * fading K' α := by
  rw [fading, Nat.cast_add, add_mul, neg_add, Real.rpow_add two_pos]; rfl

theorem fading_anti (le : K ≤ K') (α : ℝ) : fading K' α ≤ fading K α :=
  Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)

theorem fading_sq (K : ℕ) (α : ℝ) : fading K (α ^ 2) = fading (4 * K) α := by
  rw [fading, fading, ← one_div_pow, Real.logb_pow]
  exact congrArg _ (by push_cast; ring)

theorem Sizes.mono (S : Sizes K' α n N κ) (le : K ≤ K') : Sizes K α n N κ :=
  { S with
    small := (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) S.pos.le).trans S.small
    large := S.large.trans (mul_le_mul_of_nonneg_right (fading_anti le α) n.cast_nonneg) }

/-- The sizes of Theorem 5.1, with some freedom in the size of the clique. Our `α` is the square of the paper's. -/
theorem sizes_ceil (pos : 0 < α) (le_one : α ≤ 1) (small : K * α ≤ 1) (hn : 1 ≤ n)
    (large : 4 * K * lg (1 / α) ^ 2 ≤ lg n) (dense : 4 * α * √n ≤ κ) (sparse : κ ≤ 2 * √n) :
    Sizes K (α ^ 2) n ⌈n / α⌉₊ κ := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have low : n ≤ α * ⌈n / α⌉₊ := (div_le_iff₀' pos).1 (Nat.le_ceil _)
  have high : α * ⌈n / α⌉₊ ≤ 2 * n := by
    grw [Nat.ceil_lt_add_one (show 0 ≤ n / α by positivity), mul_add, mul_div_cancel₀ _ pos.ne']
    linarith
  refine ⟨by positivity, by rw [pow_two, ← mul_assoc]; exact mul_le_one₀ small pos.le le_one, ?_,
    by rwa [Real.sqrt_sq pos.le], ?_, sparse⟩
  · rw [fading_sq, fading, ← Real.two_rpow_logb (show (0 : ℝ) < n by linarith), ← Real.rpow_add two_pos]
    exact Real.one_le_rpow one_le_two (by push_cast; linarith)
  · rw [le_div_iff₀ ((div_pos (by linarith) pos).trans_le (Nat.le_ceil _))]
    linarith [mul_le_mul_of_nonneg_right dense (n.cast_nonneg (α := ℝ)),
      mul_le_mul_of_nonneg_left high (show 0 ≤ α * √n by positivity)]

end CliqueToHypergraph
