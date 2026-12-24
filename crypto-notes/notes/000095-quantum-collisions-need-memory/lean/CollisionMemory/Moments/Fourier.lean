import Shared.Probability.Fourier.Abelian

/-!
# The discrete Fourier transform of a mirrored sequence

Step 4 of Lemma 10.6 bounds the first term of a sequence by the geometric mean of two norms, through the square root of
an operator. We get the same bound by mirroring the sequence, so that it lives on a cycle, where the Fourier transform
diagonalizes both norms.
-/

noncomputable section
namespace CollisionMemory.Moments
open Finset
open ZMod (dft dft_apply stdAddChar)

section Cycle
variable {n : ℕ} [NeZero n]

theorem parseval (s : ZMod n → ℂ) : ∑ ξ, ‖dft s ξ‖ ^ 2 = n * ∑ m, ‖s m‖ ^ 2 := by
  have h := AddChar.parseval_sum s
  rw [← (ZMod.isPrimitive_stdAddChar n).sum_comp_mulShift, ← Equiv.sum_comp (.neg (ZMod n)), ZMod.card] at h
  simpa [dft_apply, mul_comm] using h

/-- The factor by which the damped difference `s (m + 1) - r s m` multiplies the frequency `ξ`. -/
def gain (r : ℝ) (ξ : ZMod n) : ℝ := ‖stdAddChar ξ - r‖

theorem norm_dft_damped (r : ℝ) (s : ZMod n → ℂ) (ξ : ZMod n) :
    ‖dft (fun m => s (m + 1) - r * s m) ξ‖ = gain r ξ * ‖dft s ξ‖ := by
  have shift : stdAddChar ξ * dft s ξ = dft (fun m => s (m + 1)) ξ := by
    rw [dft_apply, ← Equiv.sum_comp (.addRight 1), mul_sum]
    simp [dft_apply, ← mul_assoc, ← AddChar.map_add_eq_mul, add_mul]
  rw [gain, ← norm_mul, sub_mul, shift]
  simp only [dft_apply, smul_eq_mul, mul_sub, sum_sub_distrib, mul_sum, mul_left_comm]

/-- The distance from 0. Around a cycle of length `2P + 1`, it runs through `0, 1, …, P, P, …, 2, 1`. -/
def mirror (m : ZMod n) : ℕ := m.valMinAbs.natAbs

theorem mirror_natCast {m : ℕ} (le : m ≤ n) : mirror (m : ZMod n) = min m (n - m) := by
  rcases le.eq_or_lt with rfl | lt
  · simp [mirror]
  · rw [mirror, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_cast_of_lt lt]

end Cycle

/-- A sum over the edges of the cycle. -/
theorem sum_mirror (P : ℕ) (g : ℕ → ℕ → ℝ) : ∑ m : ZMod (2 * P + 1), g (mirror m) (mirror (m + 1)) =
    ∑ m ∈ range P, g m (m + 1) + g P P + ∑ m ∈ range P, g (m + 1) m := by
  have unroll (φ : ZMod (2 * P + 1) → ℝ) : ∑ m, φ m = ∑ m ∈ range (P + 1 + P), φ m :=
    sum_nbij' ZMod.val Nat.cast (fun m _ => mem_range.2 (m.val_lt.trans_eq (by ring))) (by simp) (by simp)
      (fun m hm => ZMod.val_cast_of_lt (by grind)) (by simp)
  rw [unroll, sum_range_add, sum_range_succ, ← sum_range_reflect (fun m => g (m + 1) m)]
  refine congrArg₂ _ (congrArg₂ _ (sum_congr rfl fun m hm => ?_) ?_) (sum_congr rfl fun m hm => ?_) <;>
    rw [← Nat.cast_add_one, mirror_natCast (by grind), mirror_natCast (by grind)] <;>
    exact congrArg₂ g (by grind) (by grind)

/-- The Fourier transform of the mirrored sequence. -/
def wave {V : Type} [AddCommGroup V] [Module ℂ V] (P : ℕ) (x : ℕ → V) : ZMod (2 * P + 1) → V := dft fun m => x (mirror m)

variable (P : ℕ) (x : ℕ → ℂ)

theorem sum_wave : ∑ ξ, wave P x ξ = ((2 * P + 1 : ℕ) : ℂ) * x 0 := by
  rw [← ZMod.dft_apply_zero, wave, ZMod.dft_dft]
  simp [mirror]

theorem sum_wave_sq_le : ∑ ξ, ‖wave P x ξ‖ ^ 2 ≤ (2 * P + 1 : ℕ) * (2 * ∑ m ∈ range (P + 1), ‖x m‖ ^ 2) := by
  refine (parseval _).trans_le (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have first := sum_range_succ' (fun m => ‖x m‖ ^ 2) P
  have last := sum_range_succ (fun m => ‖x m‖ ^ 2) P
  rw [sum_mirror P fun a _ => ‖x a‖ ^ 2]
  linarith [sq_nonneg ‖x 0‖]

/-- The damped norm of a sequence is the same forwards and backwards. -/
theorem damped_reverse (r : ℝ) : (1 - r ^ 2) * ‖x P‖ ^ 2 + ∑ m ∈ range P, ‖x m - r * x (m + 1)‖ ^ 2 =
    (1 - r ^ 2) * ‖x 0‖ ^ 2 + ∑ m ∈ range P, ‖x (m + 1) - r * x m‖ ^ 2 := by
  have swap (a b : ℂ) : (1 - r ^ 2) * ‖b‖ ^ 2 + ‖a - r * b‖ ^ 2 = (1 - r ^ 2) * ‖a‖ ^ 2 + ‖b - r * a‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  induction P with
  | zero => simp
  | succ P ih =>
    rw [sum_range_succ, sum_range_succ]
    linarith [swap (x P) (x (P + 1))]

theorem sum_gain_wave_sq_le {r : ℝ} (r_nonneg : 0 ≤ r) (r_le : r ≤ 1) :
    ∑ ξ, (gain r ξ * ‖wave P x ξ‖) ^ 2 ≤
      (2 * P + 1 : ℕ) * (2 * ((1 - r ^ 2) * ‖x 0‖ ^ 2 + ∑ m ∈ range P, ‖x (m + 1) - r * x m‖ ^ 2)) := by
  simp only [wave, ← norm_dft_damped]
  refine (parseval _).trans_le (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have turn : ‖x P - r * x P‖ ^ 2 ≤ (1 - r ^ 2) * ‖x P‖ ^ 2 := by
    rw [show x P - r * x P = ((1 - r : ℝ) : ℂ) * x P by push_cast; ring, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [sum_mirror P fun a b => ‖x b - r * x a‖ ^ 2]
  linarith [damped_reverse P x r, mul_nonneg (sub_nonneg.2 (pow_le_one₀ (n := 2) r_nonneg r_le)) (sq_nonneg ‖x 0‖)]

end CollisionMemory.Moments
