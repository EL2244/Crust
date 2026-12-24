import Shared.Probability.Measure.Series

/-!
# Poisson summation for real functions

Mathlib's formula, applied to `f x + f (-x)`, gives a form with cosines in place of complex exponentials.
-/

noncomputable section

open MeasureTheory Real TopologicalSpace
open scoped FourierTransform

/-- Summable bounds on the translates of a function, over every bounded interval, give Mathlib's hypothesis. -/
private theorem summable_norm_translates {E : Type*} [NormedAddCommGroup E] (g : C(ℝ, E))
    (h : ∀ R : ℝ, ∃ C : ℤ → ℝ, Summable C ∧ ∀ (k : ℤ) x, |x| ≤ R → ‖g (x + k)‖ ≤ C k) (K : Compacts ℝ) :
    Summable fun n : ℤ => ‖(g.comp (ContinuousMap.addRight n)).restrict K‖ := by
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.exists_norm_le
  obtain ⟨C, hC, le⟩ := h R
  exact hC.abs.of_nonneg_of_le (fun _ => norm_nonneg _) fun k =>
    (ContinuousMap.norm_le _ (abs_nonneg _)).2 fun x => (le k x (hR x x.2)).trans (le_abs_self _)

/-- The Fourier transform of twice the even part of a real function. -/
private theorem fourier_even_part {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    𝓕 (fun x : ℝ => ((f x + f (-x) : ℝ) : ℂ)) t = ((2 * ∫ x, f x * cos (2 * π * t * x) : ℝ) : ℂ) := by
  let wave (s x : ℝ) : ℂ := Complex.exp ((2 * π * s * x : ℝ) * Complex.I) * f x
  have int (s : ℝ) : Integrable (wave s) :=
    hf.ofReal.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc _ = ∫ x, (wave (-t) x + wave t (-x)) := by
        refine congrArg _ (funext fun x => ?_)
        simp only [wave, smul_eq_mul]
        push_cast
        ring_nf
    _ = ∫ x, (wave (-t) x + wave t x) := by
        rw [integral_add (int _) (int t).comp_neg, integral_neg_eq_self, integral_add (int _) (int _)]
    _ = _ := by
        rw [← integral_const_mul, ← integral_complex_ofReal]
        refine congrArg _ (funext fun x => ?_)
        simp only [wave]
        push_cast
        rw [Complex.cos]
        ring_nf

/-- The Poisson summation formula. The sines in the Fourier transform cancel between `m` and `-m`. -/
theorem Real.tsum_eq_tsum_integral_cos {f : ℝ → ℝ} {B : ℤ → ℝ} (cont : Continuous f) (hB : Summable B)
    (bound : ∀ (k : ℤ) x, |x| ≤ 1 / 2 → |f (x + k)| ≤ B k) {a : ℤ → ℝ}
    (transform : ∀ m : ℤ, ∫ x, f x * cos (2 * π * m * x) = a m) (ha : Summable a) : ∑' k : ℤ, f k = ∑' m, a m := by
  have wide (R : ℝ) : ∃ C : ℤ → ℝ, Summable C ∧ ∀ (k : ℤ) x, |x| ≤ R → |f (x + k)| ≤ C k := by
    refine ⟨fun k => ∑ j ∈ Finset.Icc (round (-R)) (round R), |B (k + j)|,
      summable_sum fun j _ => hB.abs.comp_injective (add_left_injective j), fun k x hx => ?_⟩
    have near := bound (k + round x) (x - round x) (abs_sub_round x)
    rw [Int.cast_add, sub_add_add_cancel] at near
    refine (near.trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun j => |B (k + j)|) (fun _ _ => abs_nonneg _) ?_)
    simp only [Finset.mem_Icc, round_eq]
    exact ⟨Int.floor_mono (by linarith [(abs_le.1 hx).1]), Int.floor_mono (by linarith [(abs_le.1 hx).2])⟩
  have int : Integrable f := integrable_of_summable_norm_Icc (f := ⟨f, cont⟩)
    (summable_norm_translates ⟨f, cont⟩ wide ⟨Set.Icc 0 1, isCompact_Icc⟩)
  let g : C(ℝ, ℂ) := ⟨fun x => ((f x + f (-x) : ℝ) : ℂ), by fun_prop⟩
  have coeff (m : ℤ) : 𝓕 (g : ℝ → ℂ) m = ((2 * a m : ℝ) : ℂ) := transform m ▸ fourier_even_part int m
  have formula := Real.tsum_eq_tsum_fourier (f := g) (summable_norm_translates g fun R => by
    obtain ⟨C, hC, le⟩ := wide R
    refine ⟨fun k => C k + C (-k), hC.add (hC.comp_injective neg_injective), fun k x hx => ?_⟩
    refine (Complex.norm_real _).trans_le ((abs_add_le _ _).trans (add_le_add (le k x hx) ?_))
    simpa only [neg_add, Int.cast_neg] using le (-k) (-x) ((abs_neg x).trans_le hx))
    ((Complex.summable_ofReal.2 (ha.mul_left 2)).congr fun m => (coeff m).symm) 0
  have values : Summable fun k : ℤ => f k := hB.of_abs_le fun k => by simpa using bound k 0 (by norm_num)
  have both : HasSum (fun k : ℤ => f k + f (-k)) (∑' k : ℤ, f k + ∑' k : ℤ, f k) :=
    values.hasSum.add (((Equiv.neg ℤ).hasSum_iff.2 values.hasSum).congr_fun fun k => by simp)
  simp only [coeff, zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at formula
  simp only [g, ContinuousMap.coe_mk, ← Complex.ofReal_tsum, Complex.ofReal_inj, both.tsum_eq, tsum_mul_left] at formula
  linarith
