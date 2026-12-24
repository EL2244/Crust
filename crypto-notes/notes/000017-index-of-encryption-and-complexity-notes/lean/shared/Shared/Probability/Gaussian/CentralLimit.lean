import Shared.Probability.Gaussian.Linear
import Shared.Probability.Basic

/-!
# The central limit theorem

Lindeberg's argument replaces independent variables by Gaussians one at a time. It gives an error bound that is a power of
the sum of the third absolute moments, though a smaller power than in the theorem of Berry and Esseen.
-/

noncomputable section

open Set MeasureTheory Real

theorem Law.ex_integral {α β : Type*} [MeasurableSpace β] (μ : Law α) {ν : Measure β} {f : α → β → ℝ} (h : ∀ a, Integrable (f a) ν) :
    Integrable (fun b => μ.ex fun a => f a b) ν ∧ (μ.ex fun a => ∫ b, f a b ∂ν) = ∫ b, (μ.ex fun a => f a b) ∂ν := by
  simp only [Law.ex_eq_sum_support]
  exact ⟨integrable_finsetSum _ fun a _ => (h a).const_mul _,
    by simp only [integral_finsetSum _ fun a _ => (h a).const_mul (μ.mass a), integral_const_mul]⟩

theorem integral_integral_add_stdNormal {f : ℝ → ℝ} (mf : Measurable f) (hf : ExpGrowth f) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (c : ℝ) :
    ∫ y, ∫ z, f (c + √v * y + √w * z) ∂stdNormal ∂stdNormal = ∫ z, f (c + √(v + w) * z) ∂stdNormal := by
  have h := congrArg (fun μ => ∫ x, f x ∂μ)
    (ProbabilityTheory.gaussianReal_conv_gaussianReal (m₁ := c) (m₂ := 0) (v₁ := v.toNNReal) (v₂ := w.toNNReal))
  simp only [← toNNReal_add hv hw, gaussianReal_toNNReal, Measure.conv, add_zero, zero_add] at h
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) mf.aestronglyMeasurable, integral_map (by fun_prop) mf.aestronglyMeasurable] at h
  exact (integral_prod (fun p : ℝ × ℝ => f (c + √v * p.1 + √w * p.2)) (by integrable_by_growth)).symm.trans h

variable {f : ℝ → ℝ} {K : ℝ}

/-- One variable is replaced by a Gaussian with the same two moments. -/
private theorem replace_one {α : Type*} (μ : Law α) {X : α → ℝ} (mean : μ.ex X = 0) (mf : Measurable f) (hf : ExpGrowth f)
    (taylor : ∀ x, ∃ a b, ∀ h, |f (x + h) - (f x + a * h + b * h ^ 2)| ≤ K * |h| ^ 3) (c : ℝ) :
    |(μ.ex fun ω => f (c + X ω)) - ∫ z, f (c + √(μ.ex fun ω => X ω ^ 2) * z) ∂stdNormal| ≤ 3 * K * μ.ex fun ω => |X ω| ^ 3 := by
  obtain ⟨a, b, near⟩ := taylor c
  have K0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (near 1)
  have square := sq_sqrt (μ.const_le_ex fun ω => sq_nonneg (X ω))
  have σ0 := sqrt_nonneg (μ.ex fun ω => X ω ^ 2)
  generalize √(μ.ex fun ω => X ω ^ 2) = σ at square σ0 ⊢
  have lyapunov : σ ^ 3 ≤ μ.ex fun ω => |X ω| ^ 3 := by
    have h : (μ.ex fun ω => 3 * σ * X ω ^ 2) ≤ μ.ex fun ω => 2 * |X ω| ^ 3 + σ ^ 3 := μ.ex_mono fun ω => by
      have pos : 0 ≤ (|X ω| - σ) ^ 2 * (2 * |X ω| + σ) := by positivity
      rw [← sq_abs]
      linarith
    rw [Law.ex_const_mul, Law.ex_add, Law.ex_const_mul, Law.ex_const, ← square] at h
    linarith
  have discrete : |(μ.ex fun ω => f (c + X ω)) - μ.ex fun ω => f c + a * X ω + b * X ω ^ 2| ≤ μ.ex fun ω => K * |X ω| ^ 3 :=
    μ.abs_ex_sub_le fun ω => near (X ω)
  rw [Law.ex_add, Law.ex_add, Law.ex_const, μ.ex_const_mul a X, μ.ex_const_mul b, μ.ex_const_mul K, mean, ← square] at discrete
  have quadratic : ∫ z, f c + a * (σ * z) + b * (σ * z) ^ 2 ∂stdNormal = f c + b * σ ^ 2 := by
    rw [integral_add (by integrable_by_growth) (by integrable_by_growth), integral_add (integrable_const _) (by integrable_by_growth)]
    rw [integral_const_mul a, integral_const_mul σ fun z => z, integral_id_stdNormal]
    simp [mul_pow, integral_const_mul]
  have quartic : ∫ z, K * σ ^ 3 * ((z ^ 2 + z ^ 4) / 2) ∂stdNormal = 2 * (K * σ ^ 3) := by
    rw [integral_const_mul, integral_div, integral_add (by integrable_by_growth) (by integrable_by_growth), integral_sq_stdNormal,
      integral_pow_four_stdNormal]
    ring
  have gaussian : |∫ z, f (c + σ * z) ∂stdNormal - (f c + b * σ ^ 2)| ≤ 2 * (K * σ ^ 3) := by
    rw [← quadratic, ← quartic, ← integral_sub (by integrable_by_growth) (by integrable_by_growth)]
    refine abs_integral_le_of_abs_le (by integrable_by_growth) fun z => (near _).trans ?_
    rw [abs_mul, abs_of_nonneg σ0, mul_pow, ← mul_assoc, show z ^ 4 = (z ^ 2) ^ 2 by ring, ← sq_abs z]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (|z| - |z| ^ 2)]) (by positivity)
  have := mul_le_mul_of_nonneg_left lyapunov K0
  obtain ⟨_, _⟩ := abs_le.1 discrete
  obtain ⟨_, _⟩ := abs_le.1 gaussian
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {ι : Type*} [Fintype ι] {α : ι → Type*} (μ : ∀ i, Law (α i)) {X : ∀ i, α i → ℝ}

/-- Lindeberg's bound, for a test function that is everywhere within `K |h|³` of a quadratic. -/
theorem Law.lindeberg (mean : ∀ i, (μ i).ex (X i) = 0) (mf : Measurable f) (hf : ExpGrowth f)
    (taylor : ∀ x, ∃ a b, ∀ h, |f (x + h) - (f x + a * h + b * h ^ 2)| ≤ K * |h| ^ 3) (s : Finset ι) (c : ℝ) :
    |((Law.pi μ).ex fun ω => f (c + ∑ i ∈ s, X i (ω i))) - ∫ z, f (c + √(∑ i ∈ s, (μ i).ex fun a => X i a ^ 2) * z) ∂stdNormal| ≤
      3 * K * ∑ i ∈ s, (μ i).ex fun a => |X i a| ^ 3 := by
  classical
  induction s using Finset.induction generalizing c with
  | empty => simp
  | insert i s hi ih =>
    have variance (i : ι) : 0 ≤ (μ i).ex fun a => X i a ^ 2 := (μ i).const_le_ex fun _ => sq_nonneg _
    have e (ω : ∀ j, α j) (a : α i) : c + ∑ j ∈ insert i s, X j (Function.update ω i a j) = c + ∑ j ∈ s, X j (ω j) + X i a := by
      rw [Finset.sum_insert hi, Function.update_self, add_comm (X i a), ← add_assoc]
      congr 2
      exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    rw [Law.ex_pi_update μ i]
    simp only [e]
    rw [Finset.sum_insert hi, Finset.sum_insert hi, mul_add,
      ← integral_integral_add_stdNormal mf hf (variance i) (Finset.sum_nonneg fun j _ => variance j)]
    refine (abs_sub_le _ _ _).trans (add_le_add
      ((Law.pi μ).abs_ex_sub_le_const fun ω => replace_one (μ i) (mean i) mf hf taylor (c + ∑ j ∈ s, X j (ω j))) ?_)
    generalize √((μ i).ex fun a => X i a ^ 2) = σ
    generalize √(∑ j ∈ s, (μ j).ex fun a => X j a ^ 2) = τ at ih ⊢
    obtain ⟨int, swap⟩ := (Law.pi μ).ex_integral (ν := stdNormal) (f := fun ω y => f (c + ∑ j ∈ s, X j (ω j) + σ * y))
      fun _ => by integrable_by_growth
    have both : Integrable (fun p : ℝ × ℝ => f (c + σ * p.1 + τ * p.2)) (stdNormal.prod stdNormal) := by integrable_by_growth
    rw [swap, ← integral_sub int both.integral_prod_left]
    exact abs_integral_le_const fun y => by simpa only [add_right_comm c _ (σ * y)] using ih (c + σ * y)

theorem abs_normalCDF_sub_taylor_le (x h : ℝ) :
    |normalCDF (x + h) - (normalCDF x + normalPDF x * h + -x * normalPDF x / 2 * h ^ 2)| ≤ |h| ^ 3 := by
  have step {u u' : ℝ → ℝ} (n : ℕ) (d : ∀ h, HasDerivAt u (u' h) h) (zero : u 0 = 0) (le : ∀ h, |u' h| ≤ |h| ^ n) (h : ℝ) :
      |u h| ≤ |h| ^ (n + 1) := by
    simpa [zero, pow_succ] using (convex_uIcc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le (C := |h| ^ n)
      (fun y _ => (d y).hasDerivWithinAt)
      (fun y hy => (le y).trans (pow_le_pow_left₀ (abs_nonneg y) (by simpa using abs_sub_left_of_mem_uIcc hy) n)) left_mem_uIcc right_mem_uIcc
  have density (h : ℝ) := (hasDerivAt_normalPDF _).comp_const_add x h
  have third (y : ℝ) : |(y ^ 2 - 1) * normalPDF y| ≤ 1 := by
    rw [abs_mul, abs_of_pos (normalPDF_pos y), normalPDF_def, ← mul_div_assoc, div_le_one sqrt_two_pi_pos]
    refine le_trans ?_ two_le_sqrt_two_pi
    rw [neg_div, exp_neg, mul_inv_le_iff₀ (exp_pos _), abs_le]
    constructor <;> linarith [add_one_le_exp (y ^ 2 / 2), sq_nonneg y]
  have second := step (u' := fun h => ((x + h) ^ 2 - 1) * normalPDF (x + h)) 0
    (fun h => ((((hasDerivAt_id' h).const_add x).fun_neg.fun_mul (density h)).sub_const (-x * normalPDF x)).congr_deriv (by ring))
    (by simp) fun h => by simpa only [pow_zero] using third _
  have first := step 1 (fun h => ((density h).fun_sub
    (((hasDerivAt_id' h).const_mul (-x * normalPDF x)).const_add (normalPDF x))).congr_deriv (by ring)) (by simp) second
  exact step 2 (fun h => (((hasDerivAt_normalCDF _).comp_const_add x h).fun_sub ((((hasDerivAt_id' h).const_mul (normalPDF x)).const_add
    (normalCDF x)).fun_add ((hasDerivAt_pow 2 h).const_mul (-x * normalPDF x / 2)))).congr_deriv (by push_cast; ring)) (by simp) first h

/-- The central limit theorem, with two free parameters for the smoothing of the step at `t`. -/
theorem Law.abs_pr_sum_le_sub_normalCDF_le (mean : ∀ i, (μ i).ex (X i) = 0) (variance : ∑ i, ((μ i).ex fun a => X i a ^ 2) = 1)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (t : ℝ) :
    |((Law.pi μ).pr fun ω => ∑ i, X i (ω i) ≤ t) - normalCDF t| ≤
      exp (-r ^ 2 / 2) + r * δ + 3 / δ ^ 3 * ∑ i, (μ i).ex fun a => |X i a| ^ 3 := by
  have smooth (u : ℝ) := Law.lindeberg (f := fun x => normalCDF ((u - x) / δ)) (K := 1 / δ ^ 3) μ mean (by fun_prop) (by fun_prop)
    (fun x => ⟨-normalPDF ((u - x) / δ) / δ, -((u - x) / δ) * normalPDF ((u - x) / δ) / 2 / δ ^ 2, fun h => by
      refine le_of_eq_of_le ?_ ((abs_normalCDF_sub_taylor_le ((u - x) / δ) (-h / δ)).trans_eq ?_)
      · rw [show (u - (x + h)) / δ = (u - x) / δ + -h / δ by ring]
        exact congrArg _ (by ring)
      · rw [abs_div, abs_neg, abs_of_pos hδ]
        ring⟩) Finset.univ 0
  simp only [variance, sqrt_one, zero_add, one_mul, mul_one_div, abs_le] at smooth
  have tail := one_sub_normalCDF_le hr
  have above (u x : ℝ) : (if x ≤ u then 1 else 0) ≤ normalCDF ((u + r * δ - x) / δ) + (1 - normalCDF r) := by
    split_ifs with h
    · linarith [normalCDF_mono ((le_div_iff₀ hδ).2 (show r * δ ≤ u + r * δ - x by linarith))]
    · linarith [normalCDF_nonneg ((u + r * δ - x) / δ), normalCDF_le_one r]
  have below (u x : ℝ) : normalCDF ((u - x) / δ) ≤ (if x ≤ u + r * δ then 1 else 0) + (1 - normalCDF r) := by
    split_ifs with h
    · linarith [normalCDF_le_one ((u - x) / δ), normalCDF_le_one r]
    · linarith [normalCDF_mono ((div_le_iff₀ hδ).2 (show u - x ≤ -r * δ by linarith)), normalCDF_neg r]
  have cdf (u : ℝ) : ∫ x, (if x ≤ u then 1 else 0) ∂stdNormal = normalCDF u := integral_ite_one measurableSet_Iic
  have plus {g : ℝ → ℝ} (hg : Integrable g stdNormal) (c : ℝ) : ∫ x, g x + c ∂stdNormal = ∫ x, g x ∂stdNormal + c := by
    simp [integral_add hg (integrable_const c)]
  have h₁ := (Law.pi μ).ex_mono fun ω => above t (∑ i, X i (ω i))
  have h₂ := (Law.pi μ).ex_mono fun ω => below (t - r * δ) (∑ i, X i (ω i))
  have h₃ := integral_mono (μ := stdNormal) (by integrable_by_growth) (by integrable_by_growth) (below (t + r * δ))
  have h₄ := integral_mono (μ := stdNormal) (by integrable_by_growth) (by integrable_by_growth) (above (t - r * δ - r * δ))
  rw [Law.ex_add, Law.ex_const] at h₁ h₂
  rw [plus (by integrable_by_growth), cdf] at h₃ h₄
  rw [sub_add_cancel] at h₂ h₄
  have window {a b : ℝ} (h : b - a = 2 * (r * δ)) : normalCDF b - normalCDF a ≤ r * δ := by
    refine (le_abs_self _).trans ((abs_normalCDF_sub_le a b).trans ?_)
    rw [h, abs_of_nonneg (by positivity), div_le_iff₀' sqrt_two_pi_pos]
    exact mul_le_mul_of_nonneg_right two_le_sqrt_two_pi (by positivity)
  rw [Law.pr_eq, abs_le]
  exact ⟨by linarith [(smooth (t - r * δ)).1, window (a := t - r * δ - r * δ) (b := t) (by ring)],
    by linarith [(smooth (t + r * δ)).2, window (a := t) (b := t + r * δ + r * δ) (by ring)]⟩

/-- The central limit theorem: a sum of independent centered variables, with total variance 1 and small third moments, has
nearly the normal distribution function. -/
theorem Law.central_limit (mean : ∀ i, (μ i).ex (X i) = 0) (variance : ∑ i, ((μ i).ex fun a => X i a ^ 2) = 1) {ε : ℝ} (hε : 0 < ε)
    (third : ∑ i, ((μ i).ex fun a => |X i a| ^ 3) ≤ ε ^ 7) (t : ℝ) :
    |((Law.pi μ).pr fun ω => ∑ i, X i (ω i) ≤ t) - normalCDF t| ≤ 5 * ε := by
  have tail : exp (-ε⁻¹ ^ 2 / 2) ≤ ε := by
    rw [neg_div, exp_neg, inv_le_comm₀ (exp_pos _) hε]
    linarith [add_one_le_exp (ε⁻¹ ^ 2 / 2), sq_nonneg (ε⁻¹ - 1)]
  refine (Law.abs_pr_sum_le_sub_normalCDF_le μ mean variance (inv_pos.2 hε).le (pow_pos hε 2) t).trans
    ((add_le_add (add_le_add tail le_rfl) (mul_le_mul_of_nonneg_left third (by positivity))).trans_eq ?_)
  field_simp
  ring
