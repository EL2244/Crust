import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! The uniform law on `(-1/2, 1/2]` is subgaussian with variance proxy `1/12`; tails of linear forms on the cube. -/
noncomputable section
namespace Vrf.Torus
open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal Nat

theorem six_pow_le (n : ℕ) : 6 ^ n * n ! ≤ (2 * n + 1)! := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Nat.factorial_succ (2 * n + 1 + 1),
      Nat.factorial_succ (2 * n + 1), Nat.factorial_succ n, pow_succ]
    calc 6 ^ n * 6 * ((n + 1) * n !) = (6 * (n + 1)) * (6 ^ n * n !) := by ring
      _ ≤ ((2 * n + 1 + 1 + 1) * (2 * n + 1 + 1)) * (2 * n + 1)! := Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by ring

theorem sinh_div_le (x : ℝ) (hx : x ≠ 0) : sinh x / x ≤ exp (x ^ 2 / 6) := by
  have h := (hasSum_sinh x).div_const x
  rw [← h.tsum_eq, exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine h.summable.tsum_le_tsum (fun i => ?_) <| NormedSpace.expSeries_summable' (x ^ 2 / 6)
  have : x ^ (2 * i + 1) / ((2 * i + 1)! : ℝ) / x = (x ^ 2) ^ i / (2 * i + 1)! := by
    rw [← pow_mul]; field_simp; ring
  rw [this]
  simp only [div_pow, smul_eq_mul, inv_mul_eq_div, div_div]
  gcongr
  exact_mod_cast six_pow_le i

/-- The uniform law on `(-1/2, 1/2]`. -/
abbrev seg : Measure ℝ := volume.restrict (Set.Ioc (-1 / 2) (1 / 2))

instance : IsProbabilityMeasure seg := ⟨by simp; norm_num⟩

theorem seg_mgf (t : ℝ) : ∫ y, exp (t * y) ∂seg ≤ exp (t ^ 2 / 24) := by
  by_cases ht : t = 0
  · simp [ht]
  rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_comp_mul_left _ ht, integral_exp]
  have := sinh_div_le (t / 2) (by simpa using ht)
  rw [sinh_eq] at this
  convert this using 1
  · rw [smul_eq_mul, show t * (1 / 2) = t / 2 by ring, show t * (-1 / 2) = -(t / 2) by ring]; field_simp
  · congr 1; ring

theorem seg_sub (m : ℝ) : HasSubgaussianMGF (fun y => m * y) (.mk (m ^ 2 / 12) (by positivity)) seg where
  integrable_exp_mul t := (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  mgf_le t := by
    have := seg_mgf (t * m)
    simp only [mgf, ← mul_assoc, NNReal.coe_mk]
    convert this using 2; ring

variable {ι : Type} [Fintype ι]

/-- The uniform law on the cube. -/
abbrev cube (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => seg

theorem form_tail (m : ι → ℝ) {X b : ℝ} (hm : ∀ v, |m v| ≤ X) (hX : 0 < X) (hb : 0 ≤ b) :
    (cube ι).real {f | b * X < ∑ v, m v * f v} ≤ exp (-6 * b ^ 2 / Fintype.card ι) := by
  have hi : iIndepFun (fun v (f : ι → ℝ) => m v * f v) (cube ι) :=
    iIndepFun_pi (X := fun v y => m v * y) fun _ => by fun_prop
  have hs : ∀ v ∈ univ, HasSubgaussianMGF (fun f : ι → ℝ => m v * f v) (.mk (X ^ 2 / 12) (by positivity)) (cube ι) := by
    intro v _
    have h0 : HasSubgaussianMGF (fun y => m v * y) (.mk (X ^ 2 / 12) (by positivity)) seg := by
      refine ⟨(seg_sub _).1, fun t => ((seg_sub _).2 t).trans ?_⟩
      have := sq_le_sq' (abs_le.1 (hm v)).1 (abs_le.1 (hm v)).2
      simp only [NNReal.coe_mk]; gcongr
    rw [← (measurePreserving_eval (fun _ : ι => seg) v).map_eq] at h0
    exact h0.of_map (measurable_pi_apply v).aemeasurable
  have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi hs (ε := b * X) (by positivity)
  have hsub : {f : ι → ℝ | b * X < ∑ v, m v * f v} ⊆ {f | b * X ≤ ∑ v, m v * f v} := fun f hf => by
    simp only [Set.mem_ofPred_eq] at hf ⊢; exact hf.le
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (this.trans (le_of_eq ?_))
  congr 1
  simp only [sum_const, card_univ, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_mk]
  by_cases h : (Fintype.card ι : ℝ) = 0
  · simp [h]
  · field_simp; ring

/-- All the forms of a matrix are at most `bX` in size on half of the cube. -/
theorem forms_half (M : ι → ι → ℝ) {X b : ℝ} (hm : ∀ u v, |M u v| ≤ X) (hX : 0 < X) (hb : 0 ≤ b)
    (h : 2 * (Fintype.card ι : ℝ) * exp (-6 * b ^ 2 / Fintype.card ι) ≤ 1 / 2) :
    1 / 2 ≤ (cube ι).real {f | ∀ u, |∑ v, M u v * f v| ≤ b * X} := by
  have hmeas : MeasurableSet {f : ι → ℝ | ∀ u, |∑ v, M u v * f v| ≤ b * X} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun u => measurableSet_le (by fun_prop) (by fun_prop)
  have hc := probReal_compl_eq_one_sub (μ := cube ι) hmeas
  have hsub : {f : ι → ℝ | ∀ u, |∑ v, M u v * f v| ≤ b * X}ᶜ ⊆
      ⋃ u ∈ (univ : Finset ι), ({f | b * X < ∑ v, M u v * f v} ∪ {f | b * X < ∑ v, -M u v * f v}) := by
    intro f hf
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, lt_abs] at hf
    obtain ⟨u, hu⟩ := hf
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, neg_mul, sum_neg_distrib]
    exact ⟨u, mem_univ _, hu⟩
  have h1 := (measureReal_mono (μ := cube ι) hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  have h2 : ∑ u, (cube ι).real ({f | b * X < ∑ v, M u v * f v} ∪ {f | b * X < ∑ v, -M u v * f v}) ≤
      ∑ _u : ι, 2 * exp (-6 * b ^ 2 / Fintype.card ι) := sum_le_sum fun u _ => by
    have a1 := form_tail (M u) (hm u) hX hb
    have a2 := form_tail (fun v => -M u v) (fun v => by simpa using hm u v) hX hb
    have := measureReal_union_le (μ := cube ι) {f | b * X < ∑ v, M u v * f v} {f | b * X < ∑ v, -M u v * f v}
    linarith
  simp only [sum_const, card_univ, nsmul_eq_mul] at h2
  linarith
end Vrf.Torus
