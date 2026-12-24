import Shared.Probability.Gaussian.Linear
import Shared.LinearAlgebra.VectorNorm

/-!
# The heat flow on a scale

To smooth a function `F` on the scale `g`, average `g ∘ F` over Gaussian noise of variance `t`, and apply the inverse of `g`.
On every scale this is a semigroup that preserves inequalities, so a statement about time one can be proved in many short
steps. The scale `exp` will give a Hölder inequality, and the scale `Φ` the isoperimetric inequality.
-/

noncomputable section
namespace ConcreteGap.Gaussian
open MeasureTheory Real Matrix Filter Topology

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Fintype ι]

theorem dot_self_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := dotProduct_self_star_nonneg x

theorem smul_dot_self (c : ℝ) (x : ι → ℝ) : (c • x) ⬝ᵥ (c • x) = c ^ 2 * (x ⬝ᵥ x) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

theorem add_dot_self (x y : ι → ℝ) : (x + y) ⬝ᵥ (x + y) = x ⬝ᵥ x + 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm y x]; ring

theorem two_mul_dot_le (x y : ι → ℝ) : 2 * (x ⬝ᵥ y) ≤ x ⬝ᵥ x + y ⬝ᵥ y := by
  have := dot_self_nonneg (x - y)
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm y x] at this
  linarith

/-- An inequality between continuous functions passes from small positive arguments to zero. -/
theorem le_at_zero {f g : ℝ → ℝ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ s, 0 < s → s < ε → f s ≤ g s) : f 0 ≤ g 0 :=
  le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ)) (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) (mem_of_superset (Ioo_mem_nhdsGT hε) fun s hs => h s hs.1 hs.2)

/-- `F` is measurable, with values between `-B` and `B`. -/
structure Bounded (B : ℝ) (F : α → ℝ) : Prop where
  measurable : Measurable F
  abs_le : ∀ x, |F x| ≤ B

/-- A scale is a continuous, strictly increasing function. -/
class IsScale (g : ℝ → ℝ) : Prop where
  continuous : Continuous g
  strictMono : StrictMono g

instance : IsScale exp := ⟨continuous_exp, exp_strictMono⟩
instance : IsScale normalCDF := ⟨continuous_normalCDF, normalCDF_strictMono⟩

variable {g : ℝ → ℝ} [hg : IsScale g] {B B' s t : ℝ}

namespace Bounded
variable {F : α → ℝ} {μ : Measure α} [IsProbabilityMeasure μ]

theorem le (hF : Bounded B F) (x : α) : F x ≤ B := (_root_.abs_le.1 (hF.abs_le x)).2

theorem ge (hF : Bounded B F) (x : α) : -B ≤ F x := (_root_.abs_le.1 (hF.abs_le x)).1

theorem nonneg [Nonempty α] (hF : Bounded B F) : 0 ≤ B := (abs_nonneg _).trans (hF.abs_le (Classical.arbitrary α))

theorem mono (hF : Bounded B F) (h : B ≤ B') : Bounded B' F := ⟨hF.measurable, fun x => (hF.abs_le x).trans h⟩

theorem comp (hF : Bounded B F) (φ : β → α) (hφ : Measurable φ := by fun_prop) : Bounded B fun y => F (φ y) :=
  ⟨hF.measurable.comp hφ, fun _ => hF.abs_le _⟩

theorem add_const (hF : Bounded B F) (c : ℝ) : Bounded (B + |c|) fun x => F x + c :=
  have := hF.measurable
  ⟨by fun_prop, fun x => (abs_add_le _ _).trans (add_le_add (hF.abs_le x) le_rfl)⟩

theorem const_mul (hF : Bounded B F) (c : ℝ) : Bounded (|c| * B) fun x => c * F x :=
  have := hF.measurable
  ⟨by fun_prop, fun x => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hF.abs_le x) (abs_nonneg c))⟩

theorem sum {V : Type*} [Fintype V] {B : V → ℝ} {F : V → α → ℝ} (hF : ∀ v, Bounded (B v) (F v)) :
    Bounded (∑ v, B v) fun x => ∑ v, F v x :=
  have := fun v => (hF v).measurable
  ⟨by fun_prop, fun x => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => (hF v).abs_le x)⟩

theorem integrable (hF : Bounded B F) : Integrable F μ := .of_bounded hF.measurable hF.abs_le

theorem scale (hF : Bounded B F) (g : ℝ → ℝ) [hg : IsScale g] : Bounded (max |g (-B)| |g B|) fun x => g (F x) :=
  ⟨hg.continuous.measurable.comp hF.measurable,
    fun x => abs_le_max_abs_abs (hg.strictMono.monotone (hF.ge x)) (hg.strictMono.monotone (hF.le x))⟩

theorem integral_scale_mem (hF : Bounded B F) (g : ℝ → ℝ) [hg : IsScale g] :
    g (-B) ≤ ∫ x, g (F x) ∂μ ∧ ∫ x, g (F x) ∂μ ≤ g B := by
  have lower := integral_mono (μ := μ) (integrable_const _) (hF.scale g).integrable fun x => hg.strictMono.monotone (hF.ge x)
  have upper := integral_mono (μ := μ) (hF.scale g).integrable (integrable_const _) fun x => hg.strictMono.monotone (hF.le x)
  rw [integral_const, probReal_univ, one_smul] at lower upper
  exact ⟨lower, upper⟩

end Bounded

/-- The heat flow of `F` for the time `t`, on the scale `g`. -/
def flow (g : ℝ → ℝ) (t : ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  Function.invFun g (∫ z, g (F (x + √t • z)) ∂stdGaussian ι)

variable {F G : (ι → ℝ) → ℝ}

theorem Bounded.near (hF : Bounded B F) (t : ℝ) (x : ι → ℝ) : Bounded B fun z : ι → ℝ => F (x + √t • z) :=
  hF.comp fun z : ι → ℝ => x + √t • z

theorem apply_flow (hF : Bounded B F) (t : ℝ) (x : ι → ℝ) :
    g (flow g t F x) = ∫ z, g (F (x + √t • z)) ∂stdGaussian ι :=
  have range := (hF.near t x).integral_scale_mem (μ := stdGaussian ι) g
  Function.invFun_eq (mem_range_of_exists_le_of_exists_ge hg.continuous ⟨_, range.1⟩ ⟨_, range.2⟩)

theorem apply_flow_one (hF : Bounded B F) : g (flow g 1 F 0) = ∫ z, g (F z) ∂stdGaussian ι := by
  simp [apply_flow hF]

theorem bounded_flow (g : ℝ → ℝ) [hg : IsScale g] (hF : Bounded B F) (t : ℝ) : Bounded B (flow g t F) where
  measurable := by
    have mF := hF.measurable
    have mg := hg.continuous.measurable
    have mean : Measurable fun x => ∫ z, g (F (x + √t • z)) ∂stdGaussian ι := .integral_prod_right (by fun_prop)
    refine measurable_of_Ioi fun a => ?_
    simpa only [← apply_flow (g := g) hF, hg.strictMono.lt_iff_lt, Set.preimage, Set.mem_Ioi] using
      ((measurable_const (a := g a)).lt mean).setOf
  abs_le x := by
    simpa only [← apply_flow (g := g) hF, hg.strictMono.le_iff_le, abs_le] using
      (hF.near t x).integral_scale_mem (μ := stdGaussian ι) g

theorem flow_zero (hF : Bounded B F) : flow g 0 F = F :=
  funext fun x => hg.strictMono.injective (by simp [apply_flow hF])

/-- The flow preserves inequalities. -/
theorem flow_mono (hF : Bounded B F) (hG : Bounded B' G) (h : ∀ x, F x ≤ G x) (t : ℝ) (x : ι → ℝ) :
    flow g t F x ≤ flow g t G x := by
  rw [← hg.strictMono.le_iff_le, apply_flow (g := g) hF, apply_flow (g := g) hG]
  exact integral_mono ((hF.near t x).scale g).integrable ((hG.near t x).scale g).integrable
    fun z => hg.strictMono.monotone (h _)

/-- The variances of independent Gaussians add up. -/
theorem integral_integral_add (hF : Bounded B F) (hs : 0 ≤ s) (ht : 0 ≤ t) (x : ι → ℝ) :
    ∫ y, ∫ z, F (x + √s • y + √t • z) ∂stdGaussian ι ∂stdGaussian ι = ∫ z, F (x + √(s + t) • z) ∂stdGaussian ι := by
  rcases hs.eq_or_lt with rfl | pos
  · simp
  have mF := hF.measurable
  have total : 0 < √(s + t) := sqrt_pos.2 (by linarith)
  have unit : (√s / √(s + t)) ^ 2 + (√t / √(s + t)) ^ 2 = 1 := by
    rw [div_pow, div_pow, sq_sqrt hs, sq_sqrt ht, sq_sqrt (by linarith), ← add_div, div_self (by linarith)]
  conv_rhs => rw [← stdGaussian_prod_map_mix unit]
  rw [integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_prod _ (.of_bounded (by fun_prop) fun _ => hF.abs_le _)]
  simp only [smul_add, smul_smul, mul_div_cancel₀ _ total.ne', add_assoc]

/-- The flow is a semigroup. -/
theorem flow_flow (hF : Bounded B F) (hs : 0 ≤ s) (ht : 0 ≤ t) : flow g s (flow g t F) = flow g (s + t) F := by
  refine funext fun x => hg.strictMono.injective ?_
  simp only [apply_flow (g := g) (bounded_flow g hF t), apply_flow (g := g) hF]
  exact integral_integral_add (hF.scale g) hs ht x

/-- On the scale `exp` the flow commutes with adding a constant. -/
theorem flow_exp_le_add (hF : Bounded B F) (hG : Bounded B' G) {x y : ι → ℝ} {c : ℝ}
    (h : ∀ w, F (x + w) ≤ G (y + w) + c) (t : ℝ) : flow exp t F x ≤ flow exp t G y + c := by
  rw [← exp_le_exp, exp_add, apply_flow (g := exp) hF, apply_flow (g := exp) hG, ← integral_mul_const]
  exact integral_mono ((hF.near t x).scale exp).integrable (((hG.near t y).scale exp).integrable.mul_const _)
    fun z => (exp_le_exp.2 (h _)).trans_eq (exp_add _ _)

/-- Dominated convergence for the flow. -/
theorem tendsto_flow_exp {F : ℕ → (ι → ℝ) → ℝ} (hF : ∀ n, Bounded B (F n)) (hG : Bounded B' G) {s : ℕ → ℝ} {x : ι → ℝ}
    (h : ∀ᵐ z ∂stdGaussian ι, Tendsto (fun n => F n (x + √(s n) • z)) atTop (𝓝 (G (x + √t • z)))) :
    Tendsto (fun n => flow exp (s n) (F n) x) atTop (𝓝 (flow exp t G x)) := by
  have means := tendsto_integral_of_dominated (fun n => (((hF n).near (s n) x).scale exp).measurable) (integrable_const _)
    (fun n => (((hF n).near (s n) x).scale exp).abs_le) (h.mono fun z hz => (continuous_exp.tendsto _).comp hz)
  simp only [← apply_flow (g := exp) hG, fun n => (apply_flow (g := exp) (hF n) (s n) x).symm] at means
  simpa only [log_exp] using means.log (exp_pos _).ne'

end ConcreteGap.Gaussian
