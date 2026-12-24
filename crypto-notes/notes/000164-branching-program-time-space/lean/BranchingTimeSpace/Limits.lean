import BranchingTimeSpace.Flips
import Shared.LinearAlgebra.Logb

/-!
# The argument ends at `n log n` (Section 4)

A location holds only `log N` bits. The two versions of a list of `m` flips coincide with probability `N⁻ᵐ`, and then the
sixteen values cancel in pairs, so `Δ` is never below `N⁻ᵐ`.
-/

namespace BranchingTimeSpace

open Real Function

/-- When the two copies of the first variable coincide, the product over the box is 1. Otherwise its mean over the other
variables is not negative. -/
theorem collision_le_boxMean {Ω : Type} (μ : Fin 4 → Law Ω) (F : (Fin 4 → Ω) → Bit) :
    (μ 0).collision ≤ boxMean μ fun u => bitSign (F u) := by
  classical
  have pair : (((μ 0).iid Bit).pr fun c => c 0 = c 1) = (μ 0).collision := by
    rw [Law.pr_pi_update _ (0 : Bit)]
    simp only [update_self, update_of_ne (one_ne_zero : (1 : Bit) ≠ 0)]
    exact Law.ex_pi_apply (fun _ : Bit => μ 0) 1 (μ 0).mass
  rw [← pair, Law.pr_eq, boxMean_succ]
  refine Law.ex_mono _ fun c => ?_
  split_ifs with same
  · have square : doubled c (fun u => bitSign (F u)) = fun _ => 1 := funext fun v => by
      rw [doubled, show (Finset.univ : Finset Bit) = {0, 1} from rfl, Finset.prod_pair zero_ne_one, same, bitSign_mul_self]
    simp [square, boxMean]
  · exact (Even.pow_nonneg (by decide) _).trans (pow_ex_le_boxMean _ _ (fun _ _ => 1) (by simp) fun _ _ _ _ => rfl)

/-- `Δₘ(f) ≥ N⁻ᵐ` for every `f`. -/
theorem inv_pow_le_Δ {N : ℕ} [NeZero N] (m : ℕ) (f : Input N → Bit) : 1 / (N : ℝ) ^ m ≤ Δ m f := by
  rw [Δ_eq_ex_boxMean]
  refine Law.const_le_ex _ fun w => le_trans ?_ (collision_le_boxMean _ _)
  exact Law.const_le_ex _ fun u => by simp [mass_unif]

theorem argumentEnds : ArgumentEnds := by
  intro N _ S k r m f p hS hk
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have p_pos : 0 < p := rpow_pos_of_pos two_pos _
  have cost : p ^ 64 ≤ 1 / N := by
    rw [← two_rpow_logb N_pos, one_div, ← rpow_neg zero_le_two, ← rpow_natCast, ← rpow_mul zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
  have no_gain : p ^ (4 * m) ≤ Δ m f ^ (1 / 16 : ℝ) := by
    refine (le_abs_self _).trans (abs_le_root_Δ (le_trans ?_ (inv_pow_le_Δ m f)))
    rw [← pow_mul, show 4 * m * 16 = 64 * m by ring, pow_mul, ← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) cost m
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact one_le_mul_of_one_le_of_one_le (one_le_rpow one_le_two (by positivity)) ((one_le_div (by positivity)).2 no_gain)

end BranchingTimeSpace
