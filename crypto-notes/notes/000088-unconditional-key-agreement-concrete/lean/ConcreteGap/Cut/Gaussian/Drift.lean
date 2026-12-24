import ConcreteGap.Cut.Gaussian.Heat
import Shared.LinearAlgebra.Estimates

/-!
# Exponential means as the best drift

Moving a Gaussian by `u` has the price `|u|²/2`. The logarithm of the mean of `exp G` is at least the mean of `G` under any
such drift, less its price. Over a short time a smooth `G` is nearly linear, and then the drift along its gradient gives
nearly equality.
-/

noncomputable section
namespace ConcreteGap.Gaussian
open MeasureTheory Real Matrix

variable {ι : Type*} [Fintype ι] {G : (ι → ℝ) → ℝ} {B M δ t : ℝ}

/-- The formula of Cameron and Martin, for an exponential. -/
theorem integral_exp_eq_drift (mG : Measurable G) (u : ι → ℝ) :
    ∫ z, exp (G z) ∂stdGaussian ι = ∫ z, exp (G (u + z) - u ⬝ᵥ z - u ⬝ᵥ u / 2) ∂stdGaussian ι := by
  have shift := integral_add_stdGaussian u (f := fun x => exp (G x - u ⬝ᵥ x + u ⬝ᵥ u / 2)) (by fun_prop)
  refine (integral_congr fun z => ?_).trans (shift.symm.trans (integral_congr fun z => ?_))
  · rw [← exp_add]; congr 1; ring
  · rw [dotProduct_add]; congr 1; ring

theorem Bounded.linearGrowth (hG : Bounded B G) : LinearGrowth G :=
  ⟨B, hG.nonneg, fun x => (hG.abs_le x).trans (le_mul_of_one_le_right hG.nonneg (by linarith [norm_nonneg x]))⟩

/-- No drift gains more than the exponential mean. -/
theorem drift_le_flow (hG : Bounded B G) (hδ : 0 ≤ δ) (x u : ι → ℝ) :
    ∫ z, G (x + √δ • z + δ • u) ∂stdGaussian ι ≤ flow exp δ G x + δ * (u ⬝ᵥ u / 2) := by
  have mG := hG.measurable
  have growth := hG.linearGrowth
  have mean := (apply_flow (g := exp) hG δ x).trans (integral_exp_eq_drift (hG.near δ x).measurable (√δ • u))
  have point (z : ι → ℝ) : x + √δ • (√δ • u + z) = x + √δ • z + δ • u := by
    rw [smul_add, smul_smul, mul_self_sqrt hδ]; abel
  simp only [point, smul_dot_self, sq_sqrt hδ] at mean
  generalize flow exp δ G x = m at mean ⊢
  generalize √δ • u = a at mean
  have tangent := integral_mono (μ := stdGaussian ι)
    (f := fun z => G (x + √δ • z + δ • u) - a ⬝ᵥ z + (1 - δ * (u ⬝ᵥ u) / 2 - m))
    (g := fun z => exp (G (x + √δ • z + δ • u) - a ⬝ᵥ z - δ * (u ⬝ᵥ u) / 2) / exp m)
    (by integrable_by_growth) (by integrable_by_growth) fun z => by
      simp only [← exp_sub]; exact le_trans (by linarith) (add_one_le_exp _)
  rw [integral_div, ← mean, div_self (exp_pos m).ne', integral_add (by integrable_by_growth) (integrable_const _),
    integral_sub (by integrable_by_growth) (by integrable_by_growth), integral_dotProduct_stdGaussian, integral_const,
    probReal_univ, one_smul] at tangent
  linarith

/-- At every point, `G` is within `M |y|²` of an affine function. -/
def Smooth (M : ℝ) (G : (ι → ℝ) → ℝ) : Prop := ∀ x, ∃ g : ι → ℝ, ∀ y, |G (x + y) - G x - g ⬝ᵥ y| ≤ M * (y ⬝ᵥ y)

theorem Smooth.sum {V : Type*} [Fintype V] {M : V → ℝ} {G : V → (ι → ℝ) → ℝ} (h : ∀ v, Smooth (M v) (G v)) :
    Smooth (∑ v, M v) fun x => ∑ v, G v x := fun x => by
  choose g near using fun v => h v x
  refine ⟨∑ v, g v, fun y => ?_⟩
  rw [sum_dotProduct, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => near v y)

theorem Smooth.const_mul (h : Smooth M G) (c : ℝ) : Smooth (|c| * M) fun x => c * G x := fun x => by
  obtain ⟨g, near⟩ := h x
  refine ⟨c • g, fun y => ?_⟩
  rw [smul_dotProduct, smul_eq_mul, ← mul_sub, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (near y) (abs_nonneg c)

theorem Smooth.mono {M' : ℝ} (h : Smooth M G) (le : M ≤ M') : Smooth M' G := fun x =>
  (h x).imp fun _ near y => (near y).trans (mul_le_mul_of_nonneg_right le (dot_self_nonneg y))

/-- Under a bounded density, the mean of `exp ⟨m, z⟩` is close to that of its tangent. -/
theorem exists_tilted_mean {w : (ι → ℝ) → ℝ} {C : ℝ} (hw : Bounded C w) (nonneg : ∀ z, 0 ≤ w z)
    (total : ∫ z, w z ∂stdGaussian ι = 1) :
    ∃ g : ι → ℝ, ∀ m, exp (g ⬝ᵥ m) ≤ ∫ z, w z * exp (m ⬝ᵥ z) ∂stdGaussian ι ∧
      ∫ z, w z * exp (m ⬝ᵥ z) ∂stdGaussian ι ≤ 1 + g ⬝ᵥ m + C * (exp (m ⬝ᵥ m / 2) - 1) := by
  have mw := hw.measurable
  have growth : ExpGrowth w := .of_bounded hw.abs_le
  obtain ⟨g, affine⟩ : ∃ g : ι → ℝ, ∀ m c, ∫ z, w z * (m ⬝ᵥ z + c) ∂stdGaussian ι = g ⬝ᵥ m + c := by
    refine ⟨fun i => ∫ z, w z * z i ∂stdGaussian ι, fun m c => ?_⟩
    simp only [mul_add, dotProduct, Finset.mul_sum]
    rw [integral_add (by integrable_by_growth) (by integrable_by_growth), integral_mul_const, total, one_mul,
      integral_finsetSum _ fun i _ => by integrable_by_growth]
    simp only [mul_comm (m _), ← mul_assoc, integral_mul_const]
  refine ⟨g, fun m => ⟨?_, ?_⟩⟩
  · have tangent := integral_mono (μ := stdGaussian ι) (f := fun z => w z * (m ⬝ᵥ z + (1 - g ⬝ᵥ m)))
      (g := fun z => w z * exp (m ⬝ᵥ z) / exp (g ⬝ᵥ m)) (by integrable_by_growth) (by integrable_by_growth) fun z => by
        simp only [mul_div_assoc, ← exp_sub]
        exact mul_le_mul_of_nonneg_left (le_trans (by linarith) (add_one_le_exp _)) (nonneg z)
    rwa [affine, integral_div, add_sub_cancel, one_le_div (exp_pos _)] at tangent
  · have rest := integral_mono (μ := stdGaussian ι) (f := fun z => w z * exp (m ⬝ᵥ z) - w z * (m ⬝ᵥ z + 1))
      (g := fun z => C * (exp (m ⬝ᵥ z) - m ⬝ᵥ z - 1)) (by integrable_by_growth) (by integrable_by_growth) fun z => by
        linarith [mul_nonneg (sub_nonneg.2 (hw.le z)) (sub_nonneg.2 (add_one_le_exp (m ⬝ᵥ z)))]
    rw [integral_const_mul] at rest
    repeat rw [integral_sub (by integrable_by_growth) (by integrable_by_growth)] at rest
    rw [affine, integral_exp_dotProduct_stdGaussian, integral_dotProduct_stdGaussian, integral_const, probReal_univ,
      one_smul] at rest
    linarith

/-- After any positive time the flow is smooth. -/
theorem smooth_flow (hG : Bounded B G) (ht : 0 < t) : Smooth ((exp (2 * B) + 4 * B + 1) / t) (flow exp t G) := by
  intro x
  have mG := hG.measurable
  have B0 := hG.nonneg
  have bounded := bounded_flow exp hG t
  obtain ⟨g, tilted⟩ := exists_tilted_mean (w := fun z => exp (G (x + √t • z) - flow exp t G x)) (C := exp (2 * B))
    ⟨by fun_prop, fun z => by rw [abs_of_pos (exp_pos _), exp_le_exp]; linarith [hG.le (x + √t • z), bounded.ge x]⟩
    (fun _ => (exp_pos _).le) (by simp only [exp_sub, integral_div, ← apply_flow (g := exp) hG, div_self (exp_pos _).ne'])
  -- The increase `D m` of the flow is the logarithm of such a mean.
  obtain ⟨D, hD⟩ : ∃ D : (ι → ℝ) → ℝ, ∀ m, D m = flow exp t G (x + √t • m) - flow exp t G x := ⟨_, fun _ => rfl⟩
  have mean (m : ι → ℝ) :
      ∫ z, exp (G (x + √t • z) - flow exp t G x) * exp (m ⬝ᵥ z) ∂stdGaussian ι = exp (D m + m ⬝ᵥ m / 2) := by
    have shift := integral_add_stdGaussian m (f := fun z => exp (G (x + √t • z))) (by fun_prop)
    simp only [smul_add, ← add_assoc] at shift
    rw [hD, sub_add_eq_add_sub, add_sub_assoc, exp_add, apply_flow (g := exp) hG, shift, ← integral_mul_const]
    exact integral_congr fun z => by simp only [← exp_add]; congr 1; ring
  simp only [mean, exp_le_exp] at tilted
  have range (m : ι → ℝ) : D m ≤ 2 * B := by linarith [hD m, bounded.le (x + √t • m), bounded.ge x]
  have near (m : ι → ℝ) : |D m - g ⬝ᵥ m| ≤ (exp (2 * B) + 4 * B + 1) * (m ⬝ᵥ m) := by
    have m0 := dot_self_nonneg m
    have := mul_nonneg (exp_pos (2 * B)).le m0
    have := mul_nonneg B0 m0
    refine abs_le.2 ⟨by linarith [(tilted m).1], ?_⟩
    rcases le_total (m ⬝ᵥ m) 1 with short | long
    · have := mul_le_mul_of_nonneg_left (exp_le_one_add_two_mul (x := m ⬝ᵥ m / 2) (by linarith) (by linarith))
        (exp_pos (2 * B)).le
      linarith [(tilted m).2, add_one_le_exp (D m + m ⬝ᵥ m / 2)]
    · linarith [range m, range g, (tilted g).1, add_dot_self g m, dot_self_nonneg (g + m), mul_le_mul_of_nonneg_left long B0]
  refine ⟨(√t)⁻¹ • g, fun y => ?_⟩
  have := near ((√t)⁻¹ • y)
  rw [hD, smul_inv_smul₀ (sqrt_pos.2 ht).ne', smul_dot_self, inv_pow, sq_sqrt ht.le, dotProduct_smul] at this
  rw [smul_dotProduct]
  exact this.trans_eq (by ring)

theorem exp_le_of_abs_le {w θ r : ℝ} (θ1 : θ ≤ 1) (r0 : 0 ≤ r) (h : |w| ≤ θ * r) :
    exp w ≤ 1 + w + θ ^ 2 * exp (3 * r) := by
  have taylor : exp w ≤ 1 + w + w ^ 2 * exp r := by
    rcases le_total w 1 with small | large
    · linarith [exp_le_one_add_add_sq small, le_mul_of_one_le_right (sq_nonneg w) (one_le_exp r0)]
    · have := exp_le_exp.2 ((le_abs_self w).trans (h.trans (mul_le_of_le_one_left r0 θ1)))
      linarith [le_mul_of_one_le_left (exp_pos r).le (one_le_pow₀ (n := 2) large)]
  have square : w ^ 2 ≤ θ ^ 2 * exp r ^ 2 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg w) h 2).trans ?_
    rw [mul_pow]; gcongr; linarith [add_one_le_exp r]
  rw [show 3 * r = r + r + r by ring, exp_add, exp_add]
  linarith [mul_le_mul_of_nonneg_right square (exp_pos r).le]

theorem integrable_exp_dot_self (B : ℝ) : Integrable (fun z : ι → ℝ => exp ((z ⬝ᵥ z + B) / 4)) (stdGaussian ι) := by
  have := Integrable.fintype_prod fun _ : ι => integrable_exp_mul_sq_stdNormal (s := 1 / 4) (by norm_num)
  refine (this.mul_const (exp (B / 4))).congr (.of_forall fun z => ?_)
  simp only [← exp_sum, ← exp_add, ← Finset.mul_sum]
  congr 1
  simp only [dotProduct, sq]; ring

/-- Over a short time, the drift along the gradient attains the exponential mean up to second order. -/
theorem flow_le_drift (hG : Bounded B G) (smooth : Smooth M G) (M0 : 0 < M) (hδ : 0 ≤ δ) (short : 24 * M * δ ≤ 1)
    (x : ι → ℝ) :
    ∃ u : ι → ℝ, flow exp δ G x + δ * (u ⬝ᵥ u / 2) ≤ ∫ z, G (x + √δ • z + δ • u) ∂stdGaussian ι +
      (24 * M * δ) ^ 2 * ∫ z, exp ((z ⬝ᵥ z + B) / 4) ∂stdGaussian ι := by
  have mG := hG.measurable
  have growth := hG.linearGrowth
  obtain ⟨u, near⟩ := smooth x
  refine ⟨u, ?_⟩
  have gradient : δ * (u ⬝ᵥ u) ≤ B := by
    have := (abs_le.1 (near ((4 * δ) • u))).1
    rw [smul_dot_self, dotProduct_smul, smul_eq_mul] at this
    have u0 := mul_nonneg hδ (dot_self_nonneg u)
    linarith [hG.le (x + (4 * δ) • u), hG.ge x, mul_le_mul_of_nonneg_right short u0]
  have point (z : ι → ℝ) : x + √δ • (√δ • u + z) = x + √δ • z + δ • u := by
    rw [smul_add, smul_smul, mul_self_sqrt hδ]; abel
  -- `W` is the difference between `G` and its tangent, after the drift.
  set W := fun z : ι → ℝ => G (x + √δ • z + δ • u) - (√δ • u) ⬝ᵥ z - (G x + δ * (u ⬝ᵥ u)) with hW
  have intW : Integrable W (stdGaussian ι) := by rw [hW]; integrable_by_growth
  have small (z : ι → ℝ) : |W z| ≤ 24 * M * δ * ((z ⬝ᵥ z + B) / 12) := by
    have h := near (√δ • (√δ • u + z))
    rw [point, smul_dot_self, dotProduct_smul, ← smul_dotProduct, add_dot_self, dotProduct_add] at h
    have cross := two_mul_dot_le (√δ • u) z
    rw [smul_dot_self, sq_sqrt hδ] at h cross
    refine le_trans (le_of_eq (congrArg _ (by simp only [hW]; ring))) (h.trans ?_)
    linarith [mul_le_mul_of_nonneg_left cross (mul_nonneg M0.le hδ), mul_le_mul_of_nonneg_left gradient (mul_nonneg M0.le hδ)]
  have mean : exp (flow exp δ G x - G x - δ * (u ⬝ᵥ u / 2)) = ∫ z, exp (W z) ∂stdGaussian ι := by
    rw [sub_sub, exp_sub, apply_flow (g := exp) hG, integral_exp_eq_drift (hG.near δ x).measurable (√δ • u), ← integral_div]
    refine integral_congr fun z => ?_
    simp only [hW, ← exp_sub, point, smul_dot_self, sq_sqrt hδ]
    congr 1; ring
  have intE := (integrable_exp_dot_self (ι := ι) B).const_mul ((24 * M * δ) ^ 2)
  have int := (integrable_const 1).fun_add intW
  have taylor := integral_mono_of_nonneg (f := fun z => exp (W z)) (.of_forall fun z => (exp_pos (W z)).le) (int.fun_add intE) <|
    .of_forall fun z => (exp_le_of_abs_le short (by linarith [dot_self_nonneg z, hG.nonneg]) (small z)).trans_eq (by congr 3; ring)
  rw [← mean, integral_add int intE, integral_add (integrable_const 1) intW, integral_const_mul] at taylor
  simp only [hW] at taylor
  rw [integral_sub (by integrable_by_growth) (integrable_const _),
    integral_sub (by integrable_by_growth) (by integrable_by_growth), integral_dotProduct_stdGaussian] at taylor
  simp only [integral_const, probReal_univ, one_smul] at taylor
  linarith [add_one_le_exp (flow exp δ G x - G x - δ * (u ⬝ᵥ u / 2))]

end ConcreteGap.Gaussian
