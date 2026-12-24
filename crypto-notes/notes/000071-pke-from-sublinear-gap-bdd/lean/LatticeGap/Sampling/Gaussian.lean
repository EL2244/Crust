import LatticeGap.Sampling.Rejection
import Shared.Probability.Gaussian.Modular
/-!
# Sampling a discrete Gaussian on the integers

Draw `x` uniformly within `t` standard deviations of 0, and keep it with probability `exp (-x² / 2σ²)`.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Finset Real

variable {α : Type} {e : α → Tree} {σ t B : α → ℕ}

private theorem window_nonempty (B : ℕ) : (Icc (-B : ℤ) B).Nonempty := ⟨0, by simp⟩

private theorem papprox_window (hB : BTime e B) :
    PApprox e fun a => (unifOn _ (window_nonempty (B a))).map Binary.mk := by
  refine ((papprox_unif_zmod (q := fun a => 2 * B a + 1) (by polytime)).map
    (f := fun a u => Binary.mk ((u.val.val : ℤ) - B a)) (by polytime)).congr fun a => ?_
  rw [← law_eq_unifOn_of_injective (X := fun u : ZMod (2 * B a + 1) => (u.val : ℤ) - B a)
    (fun u v h => ZMod.val_injective _ (by dsimp only at h; omega)) _ fun x => ?_]
  · rfl
  rw [mem_Icc]
  exact ⟨fun h => ⟨((x + B a).toNat : ℕ), by rw [ZMod.val_cast_of_lt (by omega)]; omega⟩,
    fun ⟨u, h⟩ => by have := u.val_lt; omega⟩

/-- Within one standard deviation, at least half of the draws are kept. -/
private theorem card_le_sum_gaussianWeight (σ t : ℕ) :
    ((Icc (-(t * σ : ℕ) : ℤ) (t * σ : ℕ)).card : ℝ) ≤
      (4 * t + 2 : ℕ) * ∑ x ∈ Icc (-(t * σ : ℕ) : ℤ) (t * σ : ℕ), gaussianWeight σ x := by
  obtain rfl | pos := t.eq_zero_or_pos
  · simp
  have wide := Nat.le_mul_of_pos_left σ pos
  have half (x : ℤ) (hx : x ∈ Icc 0 (σ : ℤ)) : 1 / 2 ≤ gaussianWeight σ x := by
    have le : (x : ℝ) ^ 2 ≤ σ ^ 2 := by exact_mod_cast pow_le_pow_left₀ (mem_Icc.1 hx).1 (mem_Icc.1 hx).2 2
    have : (x : ℝ) ^ 2 / (2 * σ ^ 2) ≤ 1 / 2 := div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)
    rw [gaussianWeight, neg_div]
    linarith [one_sub_le_exp_neg ((x : ℝ) ^ 2 / (2 * σ ^ 2))]
  have total := (sum_le_sum half).trans (sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc (by omega : (-(t * σ : ℕ) : ℤ) ≤ 0) (Nat.cast_le.2 wide)) fun x _ _ => (gaussianWeight_pos σ x).le)
  rw [sum_const, show (Icc 0 (σ : ℤ)).card = σ + 1 by rw [Int.card_Icc]; omega, nsmul_eq_mul] at total
  refine le_trans ?_ (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _))
  rw [show (Icc (-(t * σ : ℕ) : ℤ) (t * σ : ℕ)).card = 2 * (t * σ) + 1 by rw [Int.card_Icc]; omega]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) σ]

theorem papprox_truncatedGaussian (hσ : BTime e σ) (ht : PTime e t) :
    PApprox e fun a => (truncatedGaussian (σ a) (t a * σ a)).map Binary.mk := by
  let window (a : α) := Icc (-(t a * σ a : ℕ) : ℤ) (t a * σ a : ℕ)
  have nonempty (a : α) : (window a).Nonempty := window_nonempty _
  -- The exponent is at most `t²` inside the window, and is cut off there outside it.
  have inside (a : α) (x : ℤ) (hx : x ∈ window a) :
      exp (-(min (x ^ 2 / (2 * σ a ^ 2)) (t a ^ 2 : ℕ) : ℚ)) = gaussianWeight (σ a) x := by
    have le : (x : ℚ) ^ 2 ≤ (t a * σ a) ^ 2 := by exact_mod_cast sq_le_sq' (mem_Icc.1 hx).1 (mem_Icc.1 hx).2
    rw [min_eq_left (div_le_of_le_mul₀ (by positivity) (by positivity)
      (by push_cast; linarith [sq_nonneg (t a * σ a : ℚ)])), gaussianWeight, neg_div]
    push_cast
    rfl
  refine papprox_by_rejection (T := fun a => 4 * t a + 2)
    (fun a x => exp (-(min (x.val ^ 2 / (2 * σ a ^ 2)) (t a ^ 2 : ℕ) : ℚ)))
    (papprox_window (B := fun a => t a * σ a) (by polytime))
    (papprox_coin_exp (T := fun p => t p.1 ^ 2) (by polytime) (by polytime) fun _ =>
      ⟨le_min (by positivity) (Nat.cast_nonneg _), min_le_right _ _⟩) (by polytime)
    (fun _ _ => ⟨(exp_pos _).le, exp_le_one_iff.2 (neg_nonpos.2 (Rat.cast_nonneg.2
      (le_min (by positivity) (Nat.cast_nonneg _))))⟩)
    (fun a => (∑ x ∈ window a, gaussianWeight (σ a) x) / (window a).card) (fun a φ => ?_) fun a => ?_
  · have pos : 0 < ∑ x ∈ window a, gaussianWeight (σ a) x := sum_pos (fun _ _ => exp_pos _) (nonempty a)
    rw [Law.ex_map, Law.ex_map, ex_unifOn, ex_truncatedGaussian, mul_comm (_ / _), div_mul_div_cancel₀ pos.ne']
    exact congrArg (· / _) (sum_congr rfl fun x hx => congrArg (· * _) (inside a x hx))
  · rw [← mul_div_assoc, one_le_div (Nat.cast_pos.2 (nonempty a).card_pos)]
    exact card_le_sum_gaussianWeight (σ a) (t a)

end LatticeGap
