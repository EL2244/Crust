import Mathlib
import ConcreteGap.Cut.Certificate.Grid
import ConcreteGap.Cut.Rule.Bell

/-!
# The fixed-point numbers are lower bounds

Bounds for square roots, for the exponential function and for the Gaussian distribution function.
-/

namespace ConcreteGap.Certificate
open Real Finset
open ENNReal (ofReal)
open scoped ENNReal

theorem pi_le_piAbove : π ≤ (piAbove : ℚ) := pi_lt_d20.le.trans (by norm_num [piAbove])

theorem floor_le (x : ℚ) : (x.floor.toNat : ℝ) ≤ max (x : ℝ) 0 := by
  have cast : (x.floor.toNat : ℝ) = max (x.floor : ℝ) 0 := by exact_mod_cast Int.toNat_eq_max _
  exact cast ▸ max_le_max (by exact_mod_cast Rat.floor_le x) le_rfl

/-- The search keeps a number whose square is small enough. -/
theorem sqrtBelow_spec (x : ℚ) : 0 ≤ (sqrtBelow x : ℝ) ∧ (sqrtBelow x : ℝ) ≤ √(x : ℝ) := by
  have search (square k r : ℕ) (le : r ^ 2 ≤ square) : (Nat.rec (motive := fun _ => ℕ → ℕ) id
      (fun k lower r => bif Nat.ble ((r + 2 ^ k) ^ 2) square then lower (r + 2 ^ k) else lower r) k r) ^ 2 ≤ square := by
    induction k generalizing r with
    | zero => exact le
    | succ k ih =>
      dsimp only
      cases test : Nat.ble ((r + 2 ^ k) ^ 2) square
      exacts [ih r le, ih _ (Nat.le_of_ble_eq_true test)]
  obtain ⟨r, le, value⟩ : ∃ r : ℕ, r ^ 2 ≤ (x * 2 ^ 100).floor.toNat ∧ sqrtBelow x = r / 2 ^ 50 := by
    -- The number of bits is hidden, so that the kernel does not unroll the search.
    obtain ⟨bits, hidden⟩ : ∃ bits : ℕ, 56 = bits := ⟨_, rfl⟩
    rw [sqrtBelow, hidden]
    exact ⟨_, search _ bits 0 (Nat.zero_le _), rfl⟩
  have real := (Nat.cast_le.2 le).trans (floor_le _)
  rw [value]
  push_cast at real ⊢
  refine ⟨by positivity, ?_⟩
  rcases le_max_iff.1 real with le | zero
  · exact le_sqrt_of_sq_le (by rw [div_pow]; linarith)
  · rw [show (r : ℝ) = 0 by nlinarith, zero_div]
    exact sqrt_nonneg _

/-- A lower bound for the peak of the Gaussian density of variance `v`. -/
theorem peak_le {v : ℚ} (pos : 0 < (v : ℝ)) : (sqrtBelow (1 / (2 * piAbove * v)) : ℝ) ≤ (√(2 * π * v))⁻¹ := by
  have := pi_le_piAbove
  rw [← sqrt_inv]
  refine (sqrtBelow_spec _).2.trans (sqrt_le_sqrt ?_)
  push_cast
  rw [one_div]
  exact inv_anti₀ (by positivity) (by gcongr)

theorem shiftRight_le_div (a k : ℕ) : ((a >>> k : ℕ) : ℝ) ≤ a / 2 ^ k := by
  simpa [Nat.shiftRight_eq_div_pow] using Nat.cast_div_le (α := ℝ) (m := a) (n := 2 ^ k)

/-- An exponent is rounded up. -/
theorem le_exponent (x : ℚ) : (x : ℝ) * 2 ^ 54 ≤ exponent x := by
  have above : x * 2 ^ 54 ≤ exponent x := (Nat.lt_succ_floor _).le
  simpa using (Rat.cast_le (K := ℝ)).2 above

/-- So is a combination of two exponents, from which a third term is subtracted. -/
theorem le_exponents (a b : ℚ) (m n : ℕ) {c : ℚ} (nonneg : 0 ≤ c) :
    ((a * m + b * n - c : ℚ) : ℝ) * 2 ^ 54 ≤ (exponent a * m + exponent b * n - (c * 2 ^ 54).floor.toNat : ℕ) := by
  have third := (floor_le (c * 2 ^ 54)).trans (max_le le_rfl (Rat.cast_nonneg.2 (by linarith)))
  generalize (c * 2 ^ 54).floor.toNat = k at third ⊢
  have difference := (Nat.cast_le (α := ℝ)).2 (Nat.sub_le_iff_le_add.1 (le_refl (exponent a * m + exponent b * n - k)))
  generalize exponent a * m + exponent b * n - k = e at difference ⊢
  push_cast at third difference ⊢
  linarith [mul_le_mul_of_nonneg_right (le_exponent a) (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right (le_exponent b) (Nat.cast_nonneg n)]

/-- The start is at most `exp (-x / 2⁴²)`, because `1 + t ≤ exp t`, and each power is rounded down. -/
theorem expBelow_le {x : ℝ} {q : ℕ} (above : x * 2 ^ 54 ≤ q) : (expBelow q : ℝ) ≤ 2 ^ 96 * exp (-x) := by
  have powers (bits e y : ℕ) (t : ℝ) (le : y ≤ 2 ^ bits * exp t) (k : ℕ) :
      ((Nat.rec y (fun _ y => Nat.shiftRight (Nat.pow y (e + 1)) (bits * e)) k : ℕ) : ℝ) ≤
        2 ^ bits * exp ((e + 1 : ℕ) ^ k * t) := by
    induction k with
    | zero => simpa using le
    | succ k ih =>
      refine (shiftRight_le_div _ _).trans ?_
      rw [Nat.pow_eq, Nat.cast_pow, div_le_iff₀ (by positivity), pow_succ' ((e + 1 : ℕ) : ℝ), mul_assoc _ _ t, exp_nat_mul]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) ih _).trans_eq (by ring)
  refine (powers 96 63 _ (-x / 2 ^ 42) ?_ 7).trans_eq (congrArg (_ * exp ·) (by push_cast; ring))
  rw [Nat.sub_eq]
  by_cases large : 2 ^ 96 - q = 0
  · rw [large, Nat.cast_zero]; positivity
  · rw [Nat.cast_sub (by omega)]
    push_cast
    linarith [add_one_le_exp (-x / 2 ^ 42)]

/-- An upper bound for `exp (-x)`. -/
def expAbove (x : ℚ) : ℚ := (1 + x / 4096)⁻¹ ^ 4096

theorem le_expAbove {x : ℚ} (nonneg : 0 ≤ (x : ℝ)) : exp (-x) ≤ expAbove x := by
  suffices ∀ n : ℕ, 0 < n → exp (-x) ≤ ((1 + x / n)⁻¹ ^ n : ℚ) from this 4096 (by decide)
  intro n pos
  rw [show -(x : ℝ) = n * -(x / n) by field_simp, exp_nat_mul, exp_neg]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (by linarith [add_one_le_exp (x / n)])) n

theorem cast_le_ofReal {a k : ℕ} {x : ℝ} (le : (a : ℝ) ≤ max (2 ^ k * x) 0) : (a : ℝ≥0∞) ≤ 2 ^ k * ofReal x := by
  rcases le_max_iff.1 le with le | zero
  · simpa [ENNReal.ofReal_mul, ENNReal.ofReal_pow] using ENNReal.ofReal_le_ofReal le
  · simp [show a = 0 from Nat.le_zero.1 (by exact_mod_cast zero)]

theorem fixed_le {x : ℚ} {y : ℝ} (le : x ≤ y) : (fixed x : ℝ) ≤ max (2 ^ 64 * y) 0 :=
  (floor_le _).trans (max_le_max (by push_cast; linarith) le_rfl)

theorem scaledExp_le (scale : ℕ) {c : ℚ} {d x : ℝ} {e : ℕ} (above : x * 2 ^ 54 ≤ e) (le : c ≤ d) (nonneg : 0 ≤ d) :
    (scaledExp scale c e : ℝ≥0∞) ≤ 2 ^ scale * ofReal (d * exp (-x)) := by
  refine cast_le_ofReal (le_max_of_le_left ((shiftRight_le_div _ _).trans ?_))
  have product := mul_le_mul ((fixed_le le).trans (max_le le_rfl (by positivity))) (expBelow_le above) (by positivity)
    (by positivity)
  rw [Nat.mul_eq, Nat.shiftLeft_eq, div_le_iff₀ (by positivity)]
  push_cast
  linarith [mul_le_mul_of_nonneg_left product (by positivity : (0 : ℝ) ≤ 2 ^ scale)]

/-- For a negative argument, an even number of terms of the exponential series fall short. -/
theorem series_le_exp {u : ℝ} (nonpos : u ≤ 0) (n : ℕ) : ∑ k ∈ range (2 * n + 2), u ^ k / k.factorial ≤ exp u := by
  have derivative (m : ℕ) (u : ℝ) : HasDerivAt (fun u => exp (-u) * ∑ k ∈ range (m + 1), u ^ k / k.factorial)
      (exp (-u) * (-u ^ m / m.factorial)) u := by
    have decay := (hasDerivAt_id' u).neg.exp
    induction m with
    | zero => simpa using decay
    | succ m ih =>
      simp only [sum_range_succ _ (m + 1), mul_add]
      refine (ih.add (decay.mul ((hasDerivAt_pow (m + 1) u).div_const _))).congr_deriv ?_
      have : (m.factorial : ℝ) ≠ 0 := by positivity
      simp only [Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul, Pi.neg_apply]
      field_simp
      ring
  have mono := monotoneOn_of_hasDerivAt_nonneg (s := Set.Iic 0) (fun u _ => derivative (2 * n + 1) u)
    (fun u (le : u ≤ 0) => mul_nonneg (exp_pos _).le
      (div_nonneg (neg_nonneg.2 (Odd.pow_nonpos ⟨n, rfl⟩ le)) (Nat.cast_nonneg _))) nonpos (le_refl (0 : ℝ)) nonpos
  have one : ∑ k ∈ range (2 * n + 1 + 1), (0 : ℝ) ^ k / k.factorial = 1 := by rw [sum_range_succ']; simp
  simp only [one, neg_zero, exp_zero, mul_one] at mono
  rwa [exp_neg, inv_mul_le_iff₀ (exp_pos u), mul_one] at mono

theorem bellSeries_eq (x : ℚ) (n : ℕ) :
    ((bellSeries x n).1 : ℝ) = ∑ k ∈ range n, (-1 / 2) ^ k / k.factorial / (2 * k + 1) * (x : ℝ) ^ (2 * k + 1) ∧
      ((bellSeries x n).2 : ℝ) = (-1 / 2) ^ n / n.factorial * (x : ℝ) ^ (2 * n) := by
  induction n with
  | zero => simp [bellSeries]
  | succ n ih =>
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    simp only [bellSeries, sum_range_succ, Nat.factorial_succ]
    push_cast
    rw [ih.1, ih.2, pow_succ _ n]
    generalize (-1 / 2 : ℝ) ^ n = sign
    exact ⟨by ring, by field_simp; ring⟩

/-- The truncated series lies below the density, so its integral lies below the probability. -/
theorem chanceBetween_le {a b : ℚ} (le : (a : ℝ) ≤ b) : (Grid.chanceBetween a b : ℝ) ≤ 2 ^ 64 * (normalCDF b - normalCDF a) := by
  have nonneg := sub_nonneg.2 (normalCDF_mono le)
  refine (fixed_le ?_).trans (max_le le_rfl (by positivity))
  obtain ⟨n, even⟩ : ∃ n : ℕ, 100 = 2 * n + 2 := ⟨49, rfl⟩
  have mono := monotone_of_hasDerivAt_nonneg (fun x => ((hasDerivAt_normalCDF x).const_mul √(2 * π)).sub
    (HasDerivAt.fun_sum (u := range (2 * n + 2)) fun k _ =>
      (hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 / 2 : ℝ) ^ k / k.factorial / (2 * k + 1)))) (fun x => by
    dsimp only [Pi.zero_apply]
    rw [normalPDF_def, mul_div_cancel₀ _ sqrt_two_pi_pos.ne', sub_nonneg]
    refine le_of_eq_of_le (sum_congr rfl fun k _ => ?_) (series_le_exp (by linarith [sq_nonneg x]) n)
    rw [show -x ^ 2 / 2 = -1 / 2 * x ^ 2 by ring, mul_pow, ← pow_mul, Nat.add_sub_cancel]
    push_cast
    field_simp) le
  have peak := peak_le (v := 1) (by norm_num)
  rw [Rat.cast_one, mul_one (2 * π), ← one_div, le_div_iff₀ sqrt_two_pi_pos] at peak
  rw [Rat.cast_mul, Rat.cast_sub, even, (bellSeries_eq _ _).1, (bellSeries_eq _ _).1]
  simp only [Pi.sub_apply] at mono
  linarith [mul_le_mul_of_nonneg_left mono (sqrtBelow_spec (1 / (2 * piAbove * 1))).1,
    mul_le_mul_of_nonneg_left peak nonneg]

/-- The check that sums of step `h` resolve Gaussians of variance `v`. The constant is a little less than `2 π²`. -/
abbrev FineEnough (keep h v : ℚ) : Prop :=
  0 < h ∧ 0 < v ∧ 0 ≤ keep ∧ 2 * expAbove (19739 / 1000 * (v / h ^ 2)) ≤ 1 - keep

theorem FineEnough.resolves {keep h v : ℚ} (check : FineEnough keep h v) : Messages.Resolves keep h v := by
  have hh : (0 : ℝ) < h := by exact_mod_cast check.1
  have hv : (0 : ℝ) < v := by exact_mod_cast check.2.1
  have small : 2 * (expAbove (19739 / 1000 * (v / h ^ 2)) : ℝ) ≤ 1 - keep := by exact_mod_cast check.2.2.2
  have bound := le_expAbove (x := 19739 / 1000 * (v / h ^ 2)) (by push_cast; positivity)
  push_cast at bound
  have constant : 19739 / 1000 ≤ 2 * π ^ 2 := by have := pi_gt_d6; norm_num at this; nlinarith
  have : exp (-(2 * π ^ 2 * ((v : ℝ) / h ^ 2))) ≤ exp (-(19739 / 1000 * ((v : ℝ) / h ^ 2))) := by gcongr
  exact Messages.resolves hh hv (by exact_mod_cast check.2.2.1) (by linarith)

end ConcreteGap.Certificate
