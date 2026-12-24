import ConcreteGap.Cut.Gaussian.Holder

/-!
# Lipschitz functions of a Gaussian vector

A function with slope at most `L` has variance at most `L²`. This is the Gaussian Poincaré inequality. It comes from the Hölder
inequality for a single function, whose shifts are matched by payments alone.
-/

noncomputable section
namespace ConcreteGap.Gaussian
open MeasureTheory Real Matrix Filter Topology

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {B L : ℝ}

/-- `F` is Lipschitz with constant `L` for the Euclidean norm. -/
def HasSlope (L : ℝ) (F : (ι → ℝ) → ℝ) : Prop := ∀ x u, F (x + u) ≤ F x + L * l2Norm u

/-- `F` less its Gaussian mean. -/
def centered (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := F x + -∫ z, F z ∂stdGaussian ι

theorem integral_add_const (hF : Bounded B F) (c : ℝ) : ∫ z, F z + c ∂stdGaussian ι = ∫ z, F z ∂stdGaussian ι + c := by
  rw [integral_add hF.integrable (integrable_const c), integral_const, probReal_univ, one_smul]

theorem integral_centered (hF : Bounded B F) : ∫ z, centered F z ∂stdGaussian ι = 0 :=
  (integral_add_const hF _).trans (add_neg_cancel _)

theorem centered_add_const (hF : Bounded B F) (c : ℝ) : centered (fun x => F x + c) = centered F :=
  funext fun x => by simp only [centered, integral_add_const hF]; ring

theorem exists_bounded_centered (hF : Bounded B F) : ∃ A, Bounded A (centered F) := ⟨_, hF.add_const _⟩

namespace HasSlope

theorem abs_sub_le (h : HasSlope L F) (x y : ι → ℝ) : |F y - F x| ≤ L * l2Norm (y - x) := by
  have up := h x (y - x)
  have down := h y (x - y)
  rw [add_sub_cancel] at up down
  rw [l2Norm_sub_comm] at down
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem continuous (h : HasSlope L F) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have bound : Continuous fun y : ι → ℝ => L * l2Norm (y - x) := by simp only [l2Norm_eq_norm_toLp]; fun_prop
  exact squeeze_zero (fun _ => norm_nonneg _) (h.abs_sub_le x) (by simpa using bound.tendsto x)

theorem add_const (h : HasSlope L F) (c : ℝ) : HasSlope L fun x => F x + c := fun x u => by linarith [h x u]

theorem near (h : HasSlope L F) (t : ℝ) (x : ι → ℝ) : HasSlope (√t * L) fun z => F (x + √t • z) := fun z u => by
  have := h (x + √t • z) (√t • u)
  rw [l2Norm_real_smul, abs_of_nonneg (sqrt_nonneg t)] at this
  simp only [smul_add, ← add_assoc]
  linarith

/-- Gaussian concentration, up to a term of third order. -/
theorem integral_exp_le (h : HasSlope L F) (hF : Bounded B F) (mean : ∫ z, F z ∂stdGaussian ι = 0) {s : ℝ} (hs : 0 < s)
    (small : s ^ 2 * B ≤ 1) : ∫ z, exp (s * F z) ∂stdGaussian ι ≤ exp (s ^ 2 * (L ^ 2 / 2 + s * B ^ 2)) := by
  have matched : ShiftsMatched s (s ^ 2 * L ^ 2 / 2) fun (_ : Unit) z => s ^ 2 * F z := fun u => by
    refine ⟨fun _ => 0, fun _ => s ^ 2 * L * l2Norm u, ?_, fun _ z r hr => ?_⟩
    · rw [Fintype.sum_unique, zero_dotProduct, dotProduct_self_eq_l2Norm_sq]
      linarith [mul_nonneg hs.le (sq_nonneg (l2Norm u - s * L))]
    · have := mul_le_mul_of_nonneg_left (h z (r • u)) (sq_nonneg s)
      rw [l2Norm_real_smul, abs_of_nonneg hr] at this
      simp only [smul_zero, add_zero]
      linarith
  have holder := matched.holder (fun _ => hF.const_mul _) hs fun _ =>
    ae_of_all _ fun z => (continuous_const.mul h.continuous).continuousAt
  simp only [Fintype.sum_unique, show ∀ y, s⁻¹ * (s ^ 2 * y) = s * y from fun y => by field_simp] at holder
  have second := integral_mono (μ := stdGaussian ι) ((hF.const_mul (s ^ 2)).scale exp).integrable
    ((hF.const_mul (s ^ 2)).add_const (1 + (s ^ 2 * B) ^ 2)).integrable fun z => by
      have size := (hF.const_mul (s ^ 2)).abs_le z
      rw [abs_of_nonneg (sq_nonneg s)] at size
      linarith [exp_le_one_add_add_sq ((le_abs_self _).trans (size.trans small)), sq_abs (s ^ 2 * F z),
        pow_le_pow_left₀ (abs_nonneg _) size 2]
  rw [integral_add_const (hF.const_mul _), integral_const_mul, mean] at second
  have logarithm := log_le_sub_one_of_pos
    ((exp_pos _).trans_le ((hF.const_mul (s ^ 2)).integral_scale_mem (μ := stdGaussian ι) exp).1)
  have : s⁻¹ * log (∫ z, exp (s ^ 2 * F z) ∂stdGaussian ι) ≤ s ^ 3 * B ^ 2 := (inv_mul_le_iff₀ hs).2 (by linarith)
  exact holder.trans (exp_le_exp.2 (by linarith))

/-- **The Poincaré inequality.** -/
theorem variance_le (h : HasSlope L F) (hF : Bounded B F) : ∫ z, centered F z ^ 2 ∂stdGaussian ι ≤ L ^ 2 := by
  obtain ⟨A, hX⟩ := exists_bounded_centered hF
  have mean := integral_centered hF
  have slope : HasSlope L (centered F) := h.add_const _
  generalize centered F = X at hX mean slope ⊢
  have A0 := hX.nonneg
  have mX := hX.measurable
  have growth := hX.linearGrowth
  have limit := le_at_zero (f := fun s => (∫ z, X z ^ 2 ∂stdGaussian ι) / 2 - s * A ^ 3)
    (g := fun s => (L ^ 2 / 2 + s * A ^ 2) * exp (s ^ 2 * (L ^ 2 / 2 + s * A ^ 2)))
    (Continuous.continuousAt (by fun_prop)) (Continuous.continuousAt (by fun_prop))
    (ε := 1 / (A + 1)) (by positivity) fun s hs small => by
      rw [lt_div_iff₀ (by positivity)] at small
      have sA := mul_nonneg hs.le A0
      have upper := slope.integral_exp_le hX mean hs (by nlinarith)
      have lower := integral_mono (μ := stdGaussian ι) (f := fun z => s * X z + s ^ 2 / 2 * X z ^ 2 + (1 - (s * A) ^ 3))
        (g := fun z => exp (s * X z)) (by integrable_by_growth) (by integrable_by_growth) fun z => by
          have size := (hX.const_mul s).abs_le z
          rw [abs_of_pos hs] at size
          have taylor := (abs_le.1 (Real.exp_bound (x := s * X z) (by linarith) (n := 3) (by norm_num))).1
          norm_num [Finset.sum_range_succ, Nat.factorial, -abs_mul] at taylor
          linarith [pow_le_pow_left₀ (abs_nonneg _) size 3, pow_nonneg sA 3]
      repeat rw [integral_add (by integrable_by_growth) (by integrable_by_growth)] at lower
      simp only [integral_const_mul, mean, integral_const, probReal_univ, one_smul] at lower
      refine le_of_mul_le_mul_left ?_ (pow_pos hs 2)
      linarith [exp_sub_exp_le 0 (s ^ 2 * (L ^ 2 / 2 + s * A ^ 2)), exp_zero]
  norm_num at limit
  linarith

end HasSlope

/-- The third moment is at most `L³` times a constant that depends on the dimension. -/
theorem exists_third_moment (ι : Type*) [Fintype ι] :
    ∃ K, ∀ (F : (ι → ℝ) → ℝ) (B L : ℝ), Bounded B F → HasSlope L F → 0 ≤ L →
      ∫ z, |centered F z| ^ 3 ∂stdGaussian ι ≤ L ^ 3 * K := by
  refine ⟨∫ z, (∑ i, |z i| + ∫ y, ∑ i, |y i| ∂stdGaussian ι) ^ 3 ∂stdGaussian ι, fun F B L hF slope L0 => ?_⟩
  have near (z : ι → ℝ) : |F z + -F 0| ≤ L * ∑ i, |z i| := by
    rw [← sub_eq_add_neg]
    exact (slope.abs_sub_le 0 z).trans (mul_le_mul_of_nonneg_left (by simpa using l2Norm_le_sum_norm z) L0)
  have mean := abs_integral_le_of_abs_le (μ := stdGaussian ι) (by integrable_by_growth) near
  rw [integral_add_const hF, integral_const_mul] at mean
  generalize ∫ y, ∑ i, |y i| ∂stdGaussian ι = m at mean ⊢
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) (by integrable_by_growth) (.of_forall fun z => ?_)
  beta_reduce
  rw [← mul_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ?_) 3
  unfold centered
  constructor <;> linarith [abs_le.1 mean, abs_le.1 (near z)]

end ConcreteGap.Gaussian
