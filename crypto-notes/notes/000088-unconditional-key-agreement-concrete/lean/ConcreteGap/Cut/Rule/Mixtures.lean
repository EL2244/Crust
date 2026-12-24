import ConcreteGap.Cut.Rule.Bell
import ConcreteGap.Cut.Rule.Messages
import ConcreteGap.Cut.Rule.Weighting
import Shared.Probability.Measure.Integral

/-!
# Integrals that can be replaced by sums

A rule is not continuous. But it sees the field only through noise, and so each of our integrands, as a function of one value
of the field, is a mixture of Gaussians that are not too narrow. Its sum over a lattice is then hardly larger than its
integral. Narrowness is measured by the *precision*, the reciprocal of the variance, which adds up in a product.
-/

noncomputable section
namespace ConcreteGap.Messages
open MeasureTheory Real
open ENNReal (ofReal)
open scoped ENNReal

variable {a b h σ keep : ℝ} {f g : ℝ → ℝ≥0∞}

theorem measurable_sum {ι : Type} (W : Weighting ι) {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable fun z => W.sum fun i => f i z := by
  obtain ⟨κ, _, c, x, hW⟩ := W.isSum
  simp only [hW]
  exact .tsum fun k => measurable_const.fun_mul (hf _)

theorem lintegral_sum {ι : Type} (W : Weighting ι) {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ z, W.sum (fun i => f i z) = W.sum fun i => ∫⁻ z, f i z := by
  obtain ⟨κ, _, c, x, hW⟩ := W.isSum
  simp only [hW]
  rw [lintegral_tsum fun k => (measurable_const.fun_mul (hf _)).aemeasurable]
  exact tsum_congr fun k => lintegral_const_mul _ (hf _)

/-- A non-negative combination of Gaussian functions of precision at most `a`. -/
inductive Mixture (a : ℝ) : (ℝ → ℝ≥0∞) → Prop
  | single {p : ℝ} (t : ℝ) : 0 ≤ p → p ≤ a → Mixture a fun z => ofReal (exp (t * z - p * z ^ 2 / 2))
  | sum {ι : Type} (W : Weighting ι) {f : ι → ℝ → ℝ≥0∞} : (∀ i, Mixture a (f i)) → Mixture a fun z => W.sum fun i => f i z

namespace Mixture

theorem congr (hf : Mixture a f) (same : ∀ z, f z = g z) : Mixture a g := funext same ▸ hf

theorem mono (hf : Mixture a f) (le : a ≤ b) : Mixture b f := by
  induction hf with
  | single t nonneg small => exact single t nonneg (small.trans le)
  | sum W _ ih => exact sum W ih

theorem const_mul (hf : Mixture a f) (c : ℝ≥0∞) : Mixture a fun z => c * f z :=
  sum ((Weighting.point ()).scale c) fun _ => hf

theorem mul_const (hf : Mixture a f) (c : ℝ≥0∞) : Mixture a fun z => f z * c :=
  (hf.const_mul c).congr fun _ => mul_comm _ _

theorem const (nonneg : 0 ≤ a) (c : ℝ≥0∞) : Mixture a fun _ => c :=
  ((single 0 le_rfl nonneg).const_mul c).congr (by simp)

theorem mul (hf : Mixture a f) (hg : Mixture b g) : Mixture (a + b) fun z => f z * g z := by
  induction hf with
  | sum W _ ih => exact (sum W ih).congr fun z => W.sum_mul_const _ _
  | single t nonneg small =>
    induction hg with
    | sum W _ ih => exact (sum W ih).congr fun z => W.sum_const_mul _ _
    | single t' nonneg' small' =>
      refine (single (t + t') (add_nonneg nonneg nonneg') (add_le_add small small')).congr fun z => ?_
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      congr 2
      ring

/-- A Gaussian density of an affine function with slope `c`. -/
theorem ofBell {v : ℝ} (hv : 0 < v) (c : ℝ) {ℓ : ℝ → ℝ} (affine : ∀ z, ℓ z = c * z + ℓ 0) :
    Mixture (c ^ 2 / v) fun z => ofReal (bell v (ℓ z)) := by
  refine ((single (p := c ^ 2 / v) (-(c * ℓ 0) / v) (by positivity) le_rfl).const_mul (ofReal (bell v (ℓ 0)))).congr
    fun z => ?_
  rw [← ENNReal.ofReal_mul (bell_nonneg _ _), affine z, bell_eq, bell_eq, div_mul_eq_mul_div, ← exp_add]
  congr 3
  field_simp
  ring

theorem measurable (hf : Mixture a f) : Measurable f := by
  induction hf with
  | single => fun_prop
  | sum W _ ih => exact measurable_sum W ih

end Mixture

/-! ## The type of a vertex -/

/-- The probability that a vertex has the type `τ`, if its value before the noise is `z`. -/
def typeChance (h σ : ℝ) (τ : ℤ) (z : ℝ) : ℝ≥0∞ :=
  ofReal (normalCDF (((τ + 1) * h - z) / σ) - normalCDF ((τ * h - z) / σ))

@[fun_prop] theorem measurable_typeChance (h σ : ℝ) (τ : ℤ) : Measurable (typeChance h σ τ) := by
  have := measurable_normalCDF
  unfold typeChance
  fun_prop

theorem typeChance_neg (h σ : ℝ) (τ : ℤ) (z : ℝ) : typeChance h σ (-1 - τ) (-z) = typeChance h σ τ z := by
  have reflect (x y : ℝ) (opposite : x = -y) : normalCDF x = 1 - normalCDF y := opposite ▸ normalCDF_neg y
  rw [typeChance, typeChance, reflect _ ((τ * h - z) / σ) (by push_cast; ring),
    reflect (((-1 - τ : ℤ) * h - -z) / σ) (((τ + 1) * h - z) / σ) (by push_cast; ring), sub_sub_sub_cancel_left]

theorem lintegral_typeOf (hh : 0 < h) (hσ : 0 < σ) (z : ℝ) (φ : ℤ → ℝ≥0∞) :
    ∫⁻ w, φ (typeOf h (z + σ * w)) ∂stdNormal = ∑' τ, typeChance h σ τ z * φ τ := by
  have measurable : Measurable fun w => typeOf h (z + σ * w) := by fun_prop
  rw [← lintegral_map (f := φ) .of_discrete measurable, lintegral_countable']
  refine tsum_congr fun τ => ?_
  have interval : (fun w => typeOf h (z + σ * w)) ⁻¹' {τ} = Set.Ioc ((τ * h - z) / σ) (((τ + 1) * h - z) / σ) := by
    ext w
    rw [Set.mem_preimage, Set.mem_singleton_iff, typeOf_eq hh, Set.mem_Ioc, div_lt_iff₀ hσ, le_div_iff₀ hσ]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  rw [mul_comm, Measure.map_apply measurable trivial, interval, typeChance,
    ← stdNormal_real_Ioc (by gcongr; linarith), Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The probability of a type is a mixture of Gaussians of variance `σ²`, one for each point of an interval. -/
theorem typeChance_eq (hh : 0 < h) (hσ : 0 < σ) (τ : ℤ) (z : ℝ) :
    typeChance h σ τ z = ∫⁻ y, ofReal (bell (σ ^ 2) (y - z)) * if typeOf h y = τ then 1 else 0 := by
  rw [← lintegral_affine (by positivity) z (f := fun y => if typeOf h y = τ then 1 else 0)
    ((Measurable.of_discrete (f := fun n : ℤ => if n = τ then 1 else 0)).comp (measurable_typeOf h)), sqrt_sq hσ.le,
    lintegral_typeOf hh hσ z fun n => if n = τ then 1 else 0, tsum_eq_single τ fun n ne => by simp [ne]]
  simp

/-- A sum of mixtures, each multiplied by the probability of a type. -/
inductive Smooth (h σ a : ℝ) : (ℝ → ℝ≥0∞) → Prop
  | single (τ : ℤ) {f : ℝ → ℝ≥0∞} : Mixture a f → Smooth h σ a fun z => typeChance h σ τ z * f z
  | sum {ι : Type} (W : Weighting ι) {f : ι → ℝ → ℝ≥0∞} :
      (∀ i, Smooth h σ a (f i)) → Smooth h σ a fun z => W.sum fun i => f i z

namespace Smooth

theorem congr (hf : Smooth h σ a f) (same : ∀ z, f z = g z) : Smooth h σ a g := funext same ▸ hf

theorem types {f : ℤ → ℝ → ℝ≥0∞} (hf : ∀ τ, Mixture a (f τ)) : Smooth h σ a fun z => ∑' τ, typeChance h σ τ z * f τ z :=
  (sum (.of fun _ : ℤ => 1) fun τ => single τ (hf τ)).congr (by simp)

theorem mul (hg : Smooth h σ b g) (hf : Mixture a f) : Smooth h σ (a + b) fun z => f z * g z := by
  induction hg with
  | single τ hg => exact (single τ (hf.mul hg)).congr fun z => mul_left_comm _ _ _
  | sum W _ ih => exact (sum W ih).congr fun z => W.sum_const_mul _ _

theorem measurable (hf : Smooth h σ a f) : Measurable f := by
  induction hf with
  | single τ hf => exact (measurable_typeChance h σ τ).fun_mul hf.measurable
  | sum W _ ih => exact measurable_sum W ih

end Smooth

/-! ## From integrals to sums -/

/-- The midpoints of the types, each with the weight `keep * h`. -/
def midpoints (keep h : ℝ) : Weighting ℝ := (Weighting.of fun _ : ℤ => ofReal (keep * h)).map fun i => (i + 1 / 2) * h

theorem sum_midpoints (f : ℝ → ℝ≥0∞) : (midpoints keep h).sum f = ∑' i : ℤ, ofReal (keep * h) * f ((i + 1 / 2) * h) := rfl

theorem sum_le_lintegral_of_parts {ι : Type} (P : Weighting ℝ) (W : Weighting ι) {f : ι → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (parts : ∀ i, P.sum (f i) ≤ ∫⁻ z, f i z) :
    (P.sum fun z => W.sum fun i => f i z) ≤ ∫⁻ z, W.sum fun i => f i z := by
  rw [P.sum_comm, lintegral_sum W hf]
  exact W.sum_mono parts

theorem midpoints_bell_le (hσ : 0 < σ) (fine : Resolves keep h (1 / σ ^ 2 + a)⁻¹) {p : ℝ} (nonneg : 0 ≤ p)
    (small : p ≤ a) (t y : ℝ) :
    ((midpoints keep h).sum fun z => ofReal (bell (σ ^ 2) (y - z)) * ofReal (exp (t * z - p * z ^ 2 / 2))) ≤
      ∫⁻ z, ofReal (bell (σ ^ 2) (y - z)) * ofReal (exp (t * z - p * z ^ 2 / 2)) := by
  have hv : 0 < (1 / σ ^ 2 + p)⁻¹ := by positivity
  obtain ⟨C, m, square⟩ : ∃ C m, ∀ z, ofReal (bell (σ ^ 2) (y - z)) * ofReal (exp (t * z - p * z ^ 2 / 2)) =
      ofReal (bell (1 / σ ^ 2 + p)⁻¹ (z - m)) * ofReal C := by
    refine ⟨exp ((y / σ ^ 2 + t) ^ 2 / (1 / σ ^ 2 + p) / 2 - y ^ 2 / (2 * σ ^ 2)) / √(2 * π * σ ^ 2) *
      √(2 * π * (1 / σ ^ 2 + p)⁻¹), (y / σ ^ 2 + t) / (1 / σ ^ 2 + p), fun z => ?_⟩
    have root : √(2 * π * (1 / σ ^ 2 + p)⁻¹) ≠ 0 := by positivity
    have cancel (A B r s : ℝ) (hs : s ≠ 0) : A / s * (B / r * s) = A * B / r := by field_simp
    rw [← ENNReal.ofReal_mul (bell_nonneg _ _), ← ENNReal.ofReal_mul (bell_nonneg _ _), bell_eq, bell_eq,
      cancel _ _ _ _ root, div_mul_eq_mul_div, ← exp_add, ← exp_add]
    congr 3
    field_simp
    ring
  simp only [square]
  rw [Weighting.sum_mul_const, lintegral_mul_const _ (by fun_prop), lintegral_bell hv, sum_midpoints]
  refine mul_le_mul' (le_trans (le_of_eq (tsum_congr fun i => ?_))
    (fine (1 / σ ^ 2 + p)⁻¹ (inv_anti₀ (by positivity) (by linarith)) (m - h / 2))) le_rfl
  rw [show (i + 1 / 2) * h - m = i * h - (m - h / 2) by ring]

/-- **The sum of a smooth function over the midpoints is at most its integral.** -/
theorem Smooth.sum_le_lintegral (hf : Smooth h σ a f) (hh : 0 < h) (hσ : 0 < σ)
    (fine : Resolves keep h (1 / σ ^ 2 + a)⁻¹) : (midpoints keep h).sum f ≤ ∫⁻ z, f z := by
  induction hf with
  | sum W smooth ih => exact sum_le_lintegral_of_parts _ W (fun i => (smooth i).measurable) ih
  | single τ hf =>
    induction hf with
    | sum W mixture ih =>
      simp only [← W.sum_const_mul]
      exact sum_le_lintegral_of_parts _ W (fun i => (Smooth.single τ (mixture i)).measurable) ih
    | @single p t nonneg small =>
      obtain ⟨χ, measurable, chance⟩ : ∃ χ : ℝ → ℝ≥0∞, Measurable χ ∧
          ∀ z, typeChance h σ τ z = ∫⁻ y, ofReal (bell (σ ^ 2) (y - z)) * χ y :=
        ⟨_, (Measurable.of_discrete (f := fun n : ℤ => if n = τ then 1 else 0)).comp (measurable_typeOf h),
          typeChance_eq hh hσ τ⟩
      have inside (z : ℝ) : typeChance h σ τ z * ofReal (exp (t * z - p * z ^ 2 / 2)) =
          ∫⁻ y, ofReal (bell (σ ^ 2) (y - z)) * ofReal (exp (t * z - p * z ^ 2 / 2)) * χ y := by
        rw [chance, ← lintegral_mul_const _ (by fun_prop)]
        exact lintegral_congr fun y => mul_right_comm _ _ _
      simp only [inside]
      rw [← lintegral_sum _ fun z => by fun_prop, lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_mono fun y => ?_
      beta_reduce
      rw [Weighting.sum_mul_const, lintegral_mul_const _ (by fun_prop)]
      exact mul_le_mul' (midpoints_bell_le hσ fine nonneg small t y) le_rfl

end ConcreteGap.Messages
