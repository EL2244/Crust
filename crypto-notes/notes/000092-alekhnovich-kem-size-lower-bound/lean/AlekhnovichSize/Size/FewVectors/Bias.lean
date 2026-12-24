import AlekhnovichSize.Background.Sparse
import Shared.Algebra.Codes.Krawtchouk
import Shared.LinearAlgebra.Binomial
import Shared.LinearAlgebra.Estimates

/-!
# A parity of a vector of fixed weight has small bias (Lemma A.4(b))

The paper pairs up positions. Here the bias is a normalized Krawtchouk polynomial, and the bound follows by induction from the
three-term recurrence.
-/

noncomputable section
namespace AlekhnovichSize.FewVectors
open Complexity Cryptography Finset Real Code

variable {n s t : ℕ}

/-- The bias of a parity of `s` positions, under a uniform vector of length `n` and weight `t`. -/
def parityBias (n s t : ℕ) : ℝ := krawtchouk n t s / n.choose t

private theorem choose_pos (le : t ≤ n) : (0 : ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos le

theorem bias_fixedWeight (le : t ≤ n) (q : Str n) : (fixedWeight n t).bias q = parityBias n (hammingNorm q) t := by
  have := sum_sphere_bitSign q t
  rw [Fintype.card_fin] at this
  rw [parityBias, ← this, Law.bias, Law.ex_eq_sum_mass, sum_filter, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [mass_fixedWeight le]
  split_ifs <;> ring

theorem parityBias_comm (hs : s ≤ n) (ht : t ≤ n) : parityBias n s t = parityBias n t s := by
  rw [parityBias, parityBias, div_eq_div_iff (choose_pos ht).ne' (choose_pos hs).ne']
  linarith [choose_mul_krawtchouk n t s]

theorem parityBias_add_two (hs : s ≤ n) (ht : t + 2 ≤ n) :
    (n - (t + 1)) * parityBias n s (t + 2) = (n - 2 * s) * parityBias n s (t + 1) - (t + 1) * parityBias n s t := by
  have ht' : (t + 2 : ℝ) ≤ n := by exact_mod_cast ht
  have h₀ := (choose_pos (show t ≤ n by omega)).ne'
  have h₁ : (n - t : ℝ) ≠ 0 := by linarith
  have h₂ : (n - (t + 1) : ℝ) ≠ 0 := by linarith
  simp only [parityBias, Nat.cast_choose_succ_right]
  push_cast
  field_simp
  linarith [krawtchouk_add_two hs t]

/-- The recurrence preserves a bound whose exponent falls by `(2s - 2j - 1) / 4n` at step `j`. -/
private theorem decay_step {n s j : ℝ} (j0 : 0 ≤ j) (js : j + 1 ≤ s) (sn : 2 * s ≤ n) :
    (n - 2 * s) + j * exp ((2 * s - 2 * j + 1) / (4 * n)) ≤ (n - j) * exp (-((2 * s - 2 * j - 1) / (4 * n))) := by
  have n0 : 0 < n := by linarith
  have x0 : 0 ≤ (2 * s - 2 * j + 1) / (4 * n) := div_nonneg (by linarith) (by linarith)
  have y0 : 0 ≤ (2 * s - 2 * j - 1) / (4 * n) := div_nonneg (by linarith) (by linarith)
  have up := exp_le_one_add_two_mul x0 ((div_le_one (by linarith)).2 (by linarith))
  have hx := div_mul_cancel₀ (2 * s - 2 * j + 1) (show 4 * n ≠ 0 by positivity)
  have hy := div_mul_cancel₀ (2 * s - 2 * j - 1) (show 4 * n ≠ 0 by positivity)
  generalize (2 * s - 2 * j + 1) / (4 * n) = x at *
  generalize (2 * s - 2 * j - 1) / (4 * n) = y at *
  linarith [mul_le_mul_of_nonneg_left up j0, mul_le_mul_of_nonneg_left (add_one_le_exp (-y)) (show 0 ≤ n - j by linarith),
    mul_nonneg j0 y0, mul_nonneg x0 (show 0 ≤ n - 2 * j by linarith)]

theorem abs_parityBias_le (hs : 2 * s ≤ n) : ∀ t ≤ s, |parityBias n s t| ≤ exp (-(t * (2 * s - t) / (4 * n)))
  | 0, _ => by simp [parityBias]
  | 1, ht => by
    have n0 : (0 : ℝ) < n := by exact_mod_cast show 0 < n by omega
    have hs' : (2 * s : ℝ) ≤ n := by exact_mod_cast hs
    rw [parityBias, krawtchouk_one (by omega), Nat.choose_one_right, abs_of_nonneg (div_nonneg (by linarith) n0.le)]
    refine le_trans ?_ (add_one_le_exp _)
    rw [← neg_div, div_add_one (by positivity), div_le_div_iff₀ n0 (by positivity)]
    push_cast
    nlinarith [s.cast_nonneg (α := ℝ)]
  | t + 2, ht => by
    have hs' : (2 * s : ℝ) ≤ n := by exact_mod_cast hs
    have ht' : (t + 2 : ℝ) ≤ s := by exact_mod_cast ht
    have t0 : (0 : ℝ) ≤ t + 1 := by positivity
    have room : (0 : ℝ) < n - (t + 1) := by linarith
    have step := decay_step t0 (by linarith) hs'
    refine le_of_mul_le_mul_left ?_ room
    calc (n - (t + 1)) * |parityBias n s (t + 2)|
      _ = |(n - 2 * s) * parityBias n s (t + 1) - (t + 1) * parityBias n s t| := by
        rw [← parityBias_add_two (by omega) (by omega), abs_mul, abs_of_pos room]
      _ ≤ (n - 2 * s) * |parityBias n s (t + 1)| + (t + 1) * |parityBias n s t| :=
        (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg (sub_nonneg.2 hs')])
      _ ≤ (n - 2 * s) * exp (-((t + 1 : ℕ) * (2 * s - (t + 1 : ℕ)) / (4 * n))) + (t + 1) * exp (-(t * (2 * s - t) / (4 * n))) :=
        add_le_add (mul_le_mul_of_nonneg_left (abs_parityBias_le hs (t + 1) (by omega)) (sub_nonneg.2 hs'))
          (mul_le_mul_of_nonneg_left (abs_parityBias_le hs t (by omega)) t0)
      _ = ((n - 2 * s) + (t + 1) * exp ((2 * s - 2 * (t + 1) + 1) / (4 * n))) *
          exp (-((t + 1) * (2 * s - (t + 1)) / (4 * n))) := by
        rw [add_mul (n - 2 * s : ℝ), mul_assoc, ← exp_add]
        push_cast
        congr 3
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right step (exp_pos _).le).trans_eq <| by
        rw [mul_assoc, ← exp_add]
        push_cast
        congr 2
        ring

/-- **Lemma A.4(b).** -/
theorem abs_bias_fixedWeight_le (ht : 2 * t ≤ n) {q : Str n} (hq : 2 * hammingNorm q ≤ n) :
    |(fixedWeight n t).bias q| ≤ exp (-(t * hammingNorm q / (16 * n))) := by
  rw [bias_fixedWeight (by omega)]
  generalize hammingNorm q = s at *
  clear q
  wlog le : t ≤ s generalizing s t
  · rw [parityBias_comm (by omega) (by omega), mul_comm]
    exact this hq t ht (by omega)
  refine (abs_parityBias_le hq t le).trans (exp_le_exp.2 (neg_le_neg ?_))
  have le' : (t : ℝ) ≤ s := by exact_mod_cast le
  rw [← div_div, ← div_div]
  exact div_le_div_of_nonneg_right (by nlinarith [t.cast_nonneg (α := ℝ)]) n.cast_nonneg

end AlekhnovichSize.FewVectors
