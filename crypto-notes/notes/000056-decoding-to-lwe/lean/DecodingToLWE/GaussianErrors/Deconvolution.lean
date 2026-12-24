import DecodingToLWE.GaussianErrors.Compensation
import DecodingToLWE.Gaussians.IndependentSums
import DecodingToLWE.Samples.Bounds
import Shared.Probability.Gaussian.Modular

/-! # Noise that makes a small error Gaussian (Lemma 11.4)

Gaussian noise would drown the small errors only if its width were superpolynomial. So we solve for the noise to be added.
Near its centre a Gaussian changes little under a bounded shift, so there the error can be compensated for exactly. The rest of
the Gaussian is negligible. -/

noncomputable section
namespace DecodingToLWE
open Classical Filter Finset Real
variable {s y : ℝ} {X L : ℕ} {χ : Law ℕ}

/-! ## The middle of a Gaussian -/

theorem weight_falls (hy : 0 ≤ y) {x : ℝ} (le : y ≤ x) : gaussianWeight s x ≤ gaussianWeight s y := by
  unfold gaussianWeight; gcongr

/-- The Gaussian weight of the integers from `-X` to `X`. -/
def middleWeight (s : ℝ) (X : ℕ) : ℝ := ∑ k ∈ Icc (-(X : ℤ)) X, gaussianWeight s k

theorem one_le_middleWeight (s : ℝ) (X : ℕ) : 1 ≤ middleWeight s X := by
  simpa [middleWeight] using single_le_sum (f := fun k : ℤ => gaussianWeight s k) (fun _ _ => (gaussianWeight_pos _ _).le)
    (show 0 ∈ Icc (-(X : ℤ)) X by simp)

theorem middleWeight_pos (s : ℝ) (X : ℕ) : 0 < middleWeight s X := one_pos.trans_le (one_le_middleWeight s X)

theorem mass_middle (k : ℤ) :
    (truncatedGaussian s X).mass k = if |k| ≤ X then gaussianWeight s k / middleWeight s X else 0 := by
  rw [Law.mass_def, Law.pr_eq, ex_truncatedGaussian]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_Icc, abs_le]
  split
  exacts [rfl, zero_div _]

theorem mem_support_middle {k : ℤ} : k ∈ (truncatedGaussian s X).support ↔ |k| ≤ X := by
  rw [Law.mem_support, mass_middle]
  split
  exacts [iff_of_true (div_pos (gaussianWeight_pos _ _) (middleWeight_pos s X)).ne' ‹_›, iff_of_false (by simp) ‹_›]

/-- A shift pushes only the last `L` points over the edge. -/
theorem middle_leak (hy : 0 ≤ y) (hX : y + L ≤ X) {e : ℕ} (he : e ≤ L) :
    (truncatedGaussian s X).pr (fun k => k + e ∉ (truncatedGaussian s X).support) ≤ L * gaussianWeight s y := by
  refine (Law.pr_mono_support _ (F := fun k : ℤ => ∃ i ∈ range L, k = X - (i : ℕ)) fun k hk out => ?_).trans
    ((Law.pr_exists_mem_le_card_mul _ _ (p := gaussianWeight s y) fun i hi => ?_).trans_eq (by rw [card_range]))
  · rw [mem_support_middle, abs_le] at hk out
    exact ⟨(X - k).toNat, mem_range.2 (by omega), by omega⟩
  · have : (i : ℝ) ≤ L := by exact_mod_cast (mem_range.1 hi).le
    rw [← Law.mass_def, mass_middle]
    split
    · exact (div_le_self (gaussianWeight_pos _ _).le (one_le_middleWeight s X)).trans
        (weight_falls hy (by push_cast; linarith))
    · exact (gaussianWeight_pos _ _).le

/-- Within the middle, a shift changes the masses by a bounded factor. -/
theorem middle_smooth (hs : 0 < s) {e : ℕ} (he : e ≤ L) {k : ℤ} (hk : |k| ≤ X) :
    (truncatedGaussian s X).mass (k - e) ≤ exp (X * L / s ^ 2) * (truncatedGaussian s X).mass k := by
  rw [mass_middle (k - e)]
  split
  · have : (k : ℝ) * e ≤ X * L := by gcongr; exact_mod_cast le_of_abs_le hk
    rw [mass_middle, ite_eq_left hk, ← mul_div_assoc, gaussianWeight, gaussianWeight, ← exp_add,
      show (X : ℝ) * L / s ^ 2 = 2 * X * L / (2 * s ^ 2) by field_simp, ← add_div]
    refine div_le_div_of_nonneg_right (exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity)))
      (middleWeight_pos s X).le
    push_cast
    linarith [sq_nonneg (e : ℝ)]
  · exact mul_nonneg (exp_pos _).le (Law.mass_nonneg _ _)

/-! ## The noise -/

/-- Errors up to `L` can be compensated for within `r` widths of the centre, if they are rarer than about exp (-r L). -/
theorem exists_noise_within (q : ℕ) [NeZero q] (hs : 1 ≤ s) (bounded : ∀ e ∈ χ.support, e ≤ L) {r : ℝ} (hr : 0 ≤ r)
    (rare : exp ((r + L + 1) * L) * χ.pr (· ≠ 0) ≤ 1 / 4) :
    ∃ ν : Law (ZMod q),
      Close ((2 * L + 2) * exp (-r ^ 2 / 2)) (convolve (χ.map Nat.cast) ν) (discreteGaussianMod q s) := by
  have s0 : 0 < s := by linarith
  have y0 : 0 ≤ s * r := by positivity
  obtain ⟨X, wide, narrow⟩ : ∃ X : ℕ, s * r + L ≤ X ∧ (X : ℝ) < s * r + L + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have factor : exp (X * L / s ^ 2) ≤ exp ((r + L + 1) * L) := by
    have square : s ≤ s ^ 2 := le_self_pow₀ hs two_ne_zero
    rw [exp_le_exp, div_le_iff₀ (by positivity), mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ L0
    linarith [mul_le_mul_of_nonneg_right square hr, mul_le_mul_of_nonneg_right (hs.trans square) L0]
  obtain ⟨ν, close⟩ := exists_compensation (γ := truncatedGaussian s X) (move := fun z e => z + e) (by simp)
    (one_le_exp (by positivity)) rare
    (fun e he k hk => ((Law.pr_congr _ fun _ => eq_sub_iff_add_eq.symm).trans_le
      (middle_smooth s0 (bounded e he) (mem_support_middle.1 hk))).trans
      (mul_le_mul_of_nonneg_right factor (Law.mass_nonneg _ _)))
    fun e he => middle_leak y0 wide (bounded e he)
  have same : convolve (χ.map Nat.cast) (ν.map (Int.cast : ℤ → ZMod q)) =
      (ν.bind fun z => χ.map fun e : ℕ => z + e).map Int.cast := Law.ext' fun f => by
    simp only [convolve, Law.ex_bind, Law.ex_map, Int.cast_add, Int.cast_natCast]
    rw [Law.ex_comm]
    simp only [add_comm]
  refine ⟨ν.map Int.cast, same ▸ ((close.map _).trans (close_truncatedGaussian (NeZero.pos q) s0 X).symm).mono ?_⟩
  rw [show exp (-r ^ 2 / 2) = gaussianWeight s (s * r) from congrArg exp (by field_simp)]
  linarith [weight_falls (s := s) (x := X + 1) y0 (by linarith)]

/-- **Lemma 11.4.** Small errors plus suitable noise are Gaussian, of any width `s` ≥ 1, up to a negligible distance. -/
theorem exists_noise {ε : ℝ} (hε : 0 < ε) : ForPolynomials fun n K =>
    ∀ χ : Law ℕ, (∀ i, χ.pr (i ≤ ·) ≤ ((n : ℝ) ^ (-ε)) ^ i) → ∀ (q : ℕ) [NeZero q] (s : ℝ), 1 ≤ s →
      ∃ ν : Law (ZMod q), Close (1 / K) (convolve (χ.map Nat.cast) ν) (discreteGaussianMod q s) := .of_forall fun c => by
  -- For the distance n ^ (-c), the errors can be cut off at a constant `L`.
  obtain ⟨L, hL⟩ := exists_nat_gt (c / ε)
  have pos : (0 : ℝ) < L := lt_of_le_of_lt (by positivity) hL
  rw [div_lt_iff₀ hε] at hL
  -- For r = (log n) ^ (3/4), the factor exp (r L) is below every power of `n`, and exp (r² / 2) is above every power.
  have rare : ∀ᶠ n : ℕ in atTop, exp ((log n ^ (3 / 4 : ℝ) + L + 1) * L) * (n : ℝ) ^ (-ε) ≤ 1 / 4 := by growth
  have negligible : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) ^ (-ε)) ^ L + (2 * L + 2) * exp (-(log n ^ (3 / 4 : ℝ)) ^ 2 / 2) ≤ 1 / (n : ℝ) ^ c := by growth
  filter_upwards [rare, negligible] with n rare negligible K pos le χ tail q _ s hs
  obtain ⟨χ', bounded, nonzero, cut⟩ := exists_bounded_errors χ L
  obtain ⟨ν, gaussian⟩ := exists_noise_within q hs bounded (rpow_nonneg (log_natCast_nonneg n) _)
    ((mul_le_mul_of_nonneg_left (nonzero.trans ((tail 1).trans_eq (pow_one _))) (exp_pos _).le).trans rare)
  have weaker := one_div_nat_le pos le
  rw [Nat.cast_pow] at weaker
  exact ⟨ν, (((cut.map Nat.cast).bind_left fun x : ZMod q => ν.map (x + ·)).trans gaussian).mono (by linarith [tail L])⟩

end DecodingToLWE
