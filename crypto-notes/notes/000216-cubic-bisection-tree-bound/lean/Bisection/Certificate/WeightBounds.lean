import Bisection.Background.GaussianValues
import Bisection.Certificate.Weights
import Bisection.Rule.Grid

/-! # The integer weights bound the real ones

Every rounding in `Bisection.Certificate.Weights` goes in the safe direction. -/

open Real MeasureTheory

namespace Bisection

namespace Weights

open scoped Nat

private theorem cast_div_le {m n : ℕ} {r : ℝ} (h : (m : ℝ) / n ≤ r) : ((m / n : ℕ) : ℝ) ≤ r := Nat.cast_div_le.trans h

private theorem div_le_cast_div_add_one (m n : ℕ) : (m : ℝ) / n ≤ (m / n + 1 : ℕ) := by
  simpa [Nat.floor_div_eq_div] using (Nat.lt_floor_add_one ((m : ℝ) / n)).le

private theorem cast_sub_le {m n : ℕ} {r : ℝ} (hr : 0 ≤ r) (h : (m : ℝ) - n ≤ r) : ((m - n : ℕ) : ℝ) ≤ r := by
  rcases le_total m n with le | le
  · rwa [Nat.sub_eq_zero_of_le le, Nat.cast_zero]
  · rwa [Nat.cast_sub le]

/-! ## The density -/

theorem pow64_eq (x : ℕ) : pow64 x = x ^ 64 / (2 ^ 120) ^ 63 := by
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow]
  rfl

theorem pow64_le {x : ℕ} {t : ℝ} (h : (x : ℝ) ≤ 2 ^ 120 * exp t) : (pow64 x : ℝ) ≤ 2 ^ 120 * exp (64 * t) := by
  have scaled {S : ℕ} (hS : (0 : ℝ) < S) (h : (x : ℝ) ≤ S * exp t) : ((x ^ 64 / S ^ 63 : ℕ) : ℝ) ≤ S * exp t ^ 64 := by
    refine cast_div_le ?_
    rw [Nat.cast_pow, Nat.cast_pow, div_le_iff₀ (pow_pos hS _)]
    exact (pow_le_pow_left₀ x.cast_nonneg h 64).trans_eq (by ring)
  have := scaled (S := 2 ^ 120) (by norm_num) (by rwa [Nat.cast_pow])
  rwa [← pow64_eq, ← exp_nat_mul, Nat.cast_pow] at this

theorem raise_le {x : ℕ} {t : ℝ} (h : (x : ℝ) ≤ 2 ^ 120 * exp (t / 2 ^ 54)) : (raise x : ℝ) ≤ 2 ^ 120 * exp t :=
  (pow64_le <| pow64_le <| pow64_le <| pow64_le <| pow64_le <| pow64_le <| pow64_le <| pow64_le <| pow64_le h).trans_eq
    (by congr 2; ring)

theorem le_raise {x : ℕ} (h : 2 ^ 120 ≤ x) : 2 ^ 120 ≤ raise x := by
  have step {x : ℕ} (h : 2 ^ 120 ≤ x) : 2 ^ 120 ≤ pow64 x := by
    rw [pow64_eq, Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)), ← pow_succ']
    exact Nat.pow_le_pow_left h 64
  exact step <| step <| step <| step <| step <| step <| step <| step <| step h

theorem pdfBelow_le {a d : ℕ} {x : ℝ} (h : |x| ≤ a / d) : (pdfBelow a d : ℝ) ≤ 2 ^ 120 * normalPDF x := by
  have square : 2 ^ 65 * x ^ 2 ≤ (2 ^ 65 * a ^ 2 / d ^ 2 + 1 : ℕ) := by
    refine le_trans ?_ (div_le_cast_div_add_one _ _)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, mul_div_assoc, ← div_pow, ← sq_abs x, Nat.cast_ofNat]
    gcongr
  rw [pdfBelow]
  generalize 2 ^ 65 * a ^ 2 / d ^ 2 + 1 = q at *
  have power : (raise (2 ^ 120 - q) : ℝ) ≤ 2 ^ 120 * exp (-x ^ 2 / 2) :=
    raise_le (cast_sub_le (by positivity) (by push_cast; linarith [add_one_le_exp (-x ^ 2 / 2 / 2 ^ 54)]))
  generalize raise (2 ^ 120 - q) = p at *
  have := mul_le_mul power inv_sqrt_two_pi_bounds.1 (by norm_num) (by positivity)
  refine cast_div_le ?_
  rw [normalPDF_def, div_eq_mul_inv _ √_]
  push_cast
  linarith

theorem le_pdfAbove {a d : ℕ} {x : ℝ} (h : |x| = a / d) : 2 ^ 120 * normalPDF x ≤ pdfAbove a d := by
  have square : (2 ^ 65 * a ^ 2 / d ^ 2 : ℕ) ≤ 2 ^ 65 * x ^ 2 := by
    refine cast_div_le ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, mul_div_assoc, ← div_pow, ← h, sq_abs, Nat.cast_ofNat]
  rw [pdfAbove]
  generalize 2 ^ 65 * a ^ 2 / d ^ 2 = q at *
  have power : (raise (2 ^ 120 + q) : ℝ) ≤ 2 ^ 120 * exp (x ^ 2 / 2) :=
    raise_le (by push_cast; linarith [add_one_le_exp (x ^ 2 / 2 / 2 ^ 54)])
  have positive : (0 : ℝ) < raise (2 ^ 120 + q) :=
    Nat.cast_pos.2 (lt_of_lt_of_le (by decide) (le_raise (Nat.le_add_right _ q)))
  generalize raise (2 ^ 120 + q) = p at *
  have product : exp (-x ^ 2 / 2) * p ≤ 2 ^ 120 := by
    rwa [neg_div, exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_comm]
  have := mul_le_mul product inv_sqrt_two_pi_bounds.2 (by positivity) (by positivity)
  refine le_trans ?_ (div_le_cast_div_add_one _ _)
  rw [normalPDF_def, div_eq_mul_inv _ √_]
  push_cast
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ## The distribution function -/

theorem seriesDenominator_eq (k : ℕ) : (seriesDenominator k : ℝ) = 10000 ^ (2 * k + 1) * (2 * k + 1)‼ := by
  induction k with
  | zero => simp [seriesDenominator]
  | succ k ih =>
    rw [seriesDenominator, show (2 * (k + 1) + 1)‼ = (2 * k + 3) * (2 * k + 1)‼ from rfl, Nat.cast_mul, ih]
    push_cast
    ring

theorem seriesNumerator_eq (a k : ℕ) : (seriesNumerator a k : ℝ) = cdfSeries k (a / 10000) * seriesDenominator k := by
  induction k with
  | zero => simp [seriesNumerator, seriesDenominator, cdfSeries]
  | succ k ih =>
    have last : ((a : ℝ) / 10000) ^ (2 * (k + 1) + 1) / (2 * (k + 1) + 1)‼ * seriesDenominator (k + 1) =
        a ^ (2 * (k + 1) + 1) := by
      rw [seriesDenominator_eq, div_pow]
      field_simp
    rw [cdfSeries, Finset.sum_range_succ, ← cdfSeries, add_mul, last, seriesNumerator, Nat.add_eq, Nat.mul_eq,
      Nat.pow_eq, Nat.cast_add, Nat.cast_mul, ih, seriesDenominator]
    push_cast
    ring

/-- `timesSeries` rounds the product down, by less than 1. -/
theorem timesSeries_bounds (p a : ℕ) :
    timesSeries p a ≤ p * cdfSeries 128 (a / 10000) ∧ p * cdfSeries 128 (a / 10000) ≤ (timesSeries p a + 1 : ℕ) := by
  have exact (k : ℕ) : p * cdfSeries k (a / 10000) = (p * seriesNumerator a k : ℕ) / (seriesDenominator k : ℝ) := by
    rw [eq_div_iff (by rw [seriesDenominator_eq]; positivity), Nat.cast_mul, seriesNumerator_eq, mul_assoc]
  rw [exact, timesSeries]
  exact ⟨Nat.cast_div_le, div_le_cast_div_add_one _ _⟩

theorem cdfSeries_nonneg (n a : ℕ) : 0 ≤ cdfSeries n (a / 10000) := Finset.sum_nonneg fun _ _ => by positivity

/-- Up to 8, the terms that are left out of the series contribute at most `2 ^ (-60)`. -/
theorem remainder_le {a : ℕ} (ha : a ≤ 80000) :
    |normalCDF (a / 10000) - normalPDF (a / 10000) * cdfSeries 128 (a / 10000) - 1 / 2| ≤ 1 / 2 ^ 60 := by
  have small {n : ℕ} (h : 8 ^ (2 * n + 3) * 2 ^ 60 ≤ (2 * n + 1)‼) :
      ((a : ℝ) / 10000) ^ (2 * n + 3) / (2 * n + 1)‼ ≤ 1 / 2 ^ 60 := by
    have ha' : (a : ℝ) ≤ 80000 := by exact_mod_cast ha
    have h' : (8 : ℝ) ^ (2 * n + 3) * 2 ^ 60 ≤ (2 * n + 1)‼ := by exact_mod_cast h
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact le_trans (by gcongr; linarith) h'
  exact (abs_normalCDF_sub_series_le 128 (by positivity)).trans (small (by decide +kernel))

theorem headBelow_le {a : ℕ} (ha : a ≤ 80000) : (headBelow a : ℝ) ≤ 2 ^ 120 * normalCDF (a / 10000) := by
  have pdf : (pdfBelow a 10000 : ℝ) ≤ 2 ^ 120 * normalPDF (a / 10000) := pdfBelow_le (abs_of_nonneg (by positivity)).le
  have := (timesSeries_bounds _ a).1.trans (mul_le_mul_of_nonneg_right pdf (cdfSeries_nonneg 128 a))
  rw [headBelow]
  generalize timesSeries _ a = t at *
  push_cast
  linarith [(abs_le.1 (remainder_le ha)).1]

theorem tailBelow_le {a : ℕ} (ha : a ≤ 80000) : (tailBelow a : ℝ) ≤ 2 ^ 120 * normalCDF (-(a / 10000)) := by
  have pdf : 2 ^ 120 * normalPDF (a / 10000) ≤ pdfAbove a 10000 := le_pdfAbove (abs_of_nonneg (by positivity))
  have := (mul_le_mul_of_nonneg_right pdf (cdfSeries_nonneg 128 a)).trans (timesSeries_bounds _ a).2
  rw [tailBelow]
  generalize timesSeries _ a + 1 = t at *
  refine cast_sub_le (mul_nonneg (by positivity) (normalCDF_nonneg _)) ?_
  rw [normalCDF_neg]
  push_cast
  linarith [(abs_le.1 (remainder_le ha)).2]

theorem cdfBelow_le {n : ℤ} {x : ℝ} (h : (n : ℝ) = 10000 * x) : (cdfBelow n : ℝ) ≤ 2 ^ 120 * normalCDF x := by
  unfold cdfBelow
  split_ifs with far negative near
  · exact Nat.cast_zero.trans_le (mul_nonneg (by positivity) (normalCDF_nonneg x))
  · have : (n.natAbs : ℝ) = -n := by rw [← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega
    exact (tailBelow_le (by omega)).trans_eq (by congr 2; linarith)
  · have : (n.natAbs : ℝ) = n := by rw [← Int.cast_natCast]; congr 1; omega
    exact (headBelow_le (by omega)).trans_eq (by congr 2; linarith)
  · have : (80000 : ℝ) ≤ n := by exact_mod_cast not_lt.1 near
    exact (headBelow_le le_rfl).trans
      (mul_le_mul_of_nonneg_left (normalCDF_mono (by push_cast; linarith)) (by positivity))

end Weights

open Weights

/-! ## The three kinds of weights -/

private theorem abs_grid (x : ℤ) : |δ * x / 1| = x.natAbs / (32 : ℕ) := by
  rw [Nat.cast_natAbs, div_one, abs_mul, δ, abs_of_nonneg (by norm_num)]
  push_cast
  ring

theorem densityBelow_le (x : ℤ) : (densityBelow x : ℝ) ≤ 2 ^ 60 * density x := by
  have := pdfBelow_le (abs_grid x).le
  refine cast_div_le ?_
  rw [density, φ]
  generalize normalPDF _ = p at *
  rw [δ]
  push_cast
  linarith

theorem le_densityAbove (x : ℤ) : 2 ^ 60 * density x ≤ densityAbove x := by
  have := le_pdfAbove (abs_grid x)
  refine le_trans ?_ (div_le_cast_div_add_one _ _)
  rw [density, φ]
  generalize normalPDF _ = p at *
  rw [δ]
  push_cast
  linarith

theorem abs_β_sub_le : |706329503268481628 - 10 ^ 18 * β| ≤ 1 := by
  have below : 706329503268481628 / 10 ^ 18 ≤ β := by rw [β, τ, le_sqrt' (by norm_num)]; norm_num
  have above : β ≤ 706329503268481629 / 10 ^ 18 := by rw [β, τ, sqrt_le_left (by norm_num)]; norm_num
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem noiseBelow_le (x z : ℤ) : (noiseBelow x z : ℝ) ≤ 2 ^ 60 * noise x z := by
  have distance : |(δ * x - β * (δ * z)) / τ| ≤
      ((10 ^ 18 * x - 706329503268481628 * z).natAbs + z.natAbs : ℕ) / (15 * 10 ^ 17 : ℕ) := by
    have split : (δ * x - β * (δ * z)) / τ =
        ((10 ^ 18 * x - 706329503268481628 * z : ℤ) + (706329503268481628 - 10 ^ 18 * β) * z) / (15 * 10 ^ 17 : ℕ) := by
      rw [δ, τ]
      push_cast
      ring
    rw [split, abs_div, Nat.abs_cast, Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    gcongr
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) abs_β_sub_le
  have := pdfBelow_le distance
  refine cast_div_le ?_
  rw [noise, φ]
  generalize normalPDF _ = p at *
  generalize pdfBelow _ _ = q at *
  rw [κ, δ, τ]
  push_cast
  linarith

/-- The probabilities of the four labels, in terms of the Gaussian distribution function. -/
theorem labelProbability_eq (l : Label) (s : ℝ) : labelProbability l s = match l with
    | .pinnedBlue => normalCDF (8 * (-(115 / 64) - s))
    | .blue => normalCDF (8 * (-0.0319 - s)) - normalCDF (8 * (-(115 / 64) - s))
    | .red => normalCDF (8 * (115 / 64 - s)) - normalCDF (8 * (-0.0319 - s))
    | .pinnedRed => 1 - normalCDF (8 * (115 / 64 - s)) := by
  have same {A : Set ℝ} (h : ∀ w, labelOf (s + σ * w) = l ↔ w ∈ A) : labelProbability l s = stdNormal.real A :=
    congrArg _ (Set.ext h)
  unfold labelOf σ at same
  cases l
  · exact same (A := .Iic _) fun w => by rw [Set.mem_Iic]; grind
  · exact (same fun w => by rw [Set.mem_Ioc]; grind).trans (stdNormal_real_Ioc (by linarith))
  · exact (same fun w => by rw [Set.mem_Ioc]; grind).trans (stdNormal_real_Ioc (by linarith))
  · exact (same fun w => by rw [Set.mem_Ioi]; grind).trans (stdNormal_real_Ioi _)

theorem chanceBelow_le (l : Label) (s : ℤ) : (chanceBelow l s : ℝ) ≤ 2 ^ 60 * chance l s := by
  have scale {n : ℕ} (h : (n : ℝ) ≤ 2 ^ 120 * chance l s) : ((n / 2 ^ 60 : ℕ) : ℝ) ≤ 2 ^ 60 * chance l s :=
    cast_div_le (by push_cast; linarith)
  have between {m n : ℤ} {a b : ℝ} (h : chance l s = normalCDF b - normalCDF a) (hm : (m : ℝ) = 10000 * -a)
      (hn : (n : ℝ) = 10000 * b) : ((cdfBelow m + cdfBelow n - 2 ^ 120 : ℕ) : ℝ) ≤ 2 ^ 120 * chance l s := by
    refine cast_sub_le (mul_nonneg (by positivity) measureReal_nonneg) ?_
    push_cast
    linarith [cdfBelow_le hm, cdfBelow_le hn, normalCDF_neg a]
  have formula : chance l s = _ := labelProbability_eq l (δ * s)
  rw [δ] at formula
  cases l <;> refine scale ?_
  · exact formula ▸ cdfBelow_le (by push_cast; ring)
  · exact between formula (by push_cast; ring) (by push_cast; linarith)
  · exact between formula (by push_cast; linarith) (by push_cast; ring)
  · exact (formula.trans (normalCDF_neg _).symm) ▸ cdfBelow_le (by push_cast; ring)

end Bisection
