import Mathlib
import Shared.Probability.Measure.Calculus
import Shared.Probability.Measure.Pi

/-!
# The second derivatives of a bounded function are small on average

We average over three independent parameters, each with a tent-shaped density on an interval. The mean of `f''` against the
density `1 - |s|` is the second difference `f(1) - 2 f(0) + f(-1)`. (The paper uses a smooth density.)
-/

noncomputable section
namespace Forrelation
open MeasureTheory Function

/-! ## One parameter -/

/-- The law with the density `1 - |s|` on `[-1, 1]`. -/
def tent : Measure ℝ := volume.withDensity fun s => ENNReal.ofReal (max 0 (1 - |s|))

theorem integral_tent {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ s, f s ∂tent = (∫ s in (-1 : ℝ)..0, (1 + s) * f s) + ∫ s in (0 : ℝ)..1, (1 - s) * f s := by
  have density : Continuous fun s : ℝ => max 0 (1 - |s|) := by fun_prop
  have cont : Continuous fun s : ℝ => max 0 (1 - |s|) * f s := density.mul hf
  calc ∫ s, f s ∂tent = ∫ s in (-1 : ℝ)..1, max 0 (1 - |s|) * f s := by
        rw [tent, integral_withDensity density.measurable (fun _ => le_max_left _ _) hf.measurable,
          intervalIntegral.integral_eq_integral_of_support_subset]
        exact support_subset_iff'.2 fun s outside => by rw [max_eq_left (by grind), zero_mul]
    _ = _ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable _ 0) (cont.intervalIntegrable 0 _)]
        congr 1 <;> refine intervalIntegral.integral_congr fun s hs => congrArg (· * f s) ?_ <;>
          rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at hs <;> grind

/-- Integration by parts, twice. -/
theorem integral_tent_second_derivative {f f' f'' : ℝ → ℝ} (h : ∀ s, HasDerivAt f (f' s) s) (h' : ∀ s, HasDerivAt f' (f'' s) s)
    (cont : Continuous f'') : ∫ s, f'' s ∂tent = f 1 - 2 * f 0 + f (-1) := by
  have left (s : ℝ) : HasDerivAt (fun s => (1 + s) * f' s - f s) ((1 + s) * f'' s) s :=
    ((((hasDerivAt_id' s).const_add 1).mul (h' s)).sub (h s)).congr_deriv (by ring)
  have right (s : ℝ) : HasDerivAt (fun s => (1 - s) * f' s + f s) ((1 - s) * f'' s) s :=
    ((((hasDerivAt_id' s).const_sub 1).mul (h' s)).add (h s)).congr_deriv (by ring)
  rw [integral_tent cont,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => left s) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => right s) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

instance : IsProbabilityMeasure tent := by
  have total := integral_tent_second_derivative (f := fun s => s ^ 2 / 2)
    (fun s => ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by simp)) hasDerivAt_id' continuous_const
  rw [integral_const, smul_eq_mul] at total
  exact isProbabilityMeasure_iff_real.2 (by linarith)

theorem ae_tent : ∀ᵐ s ∂tent, |s| ≤ 1 :=
  (ae_withDensity_iff (by fun_prop)).2 (.of_forall fun s ne => le_of_lt (by simpa using ne))

/-! ## Three parameters -/

/-- The parameters `t = (x, y, z)`. -/
abbrev Params : Type := Fin 3 → ℝ

/-- `f'` is the partial derivative of `f` in the parameter number `k`. -/
def HasPartial (k : Fin 3) (f f' : Params → ℝ) : Prop := ∀ t s, HasDerivAt (fun s => f (update t k s)) (f' (update t k s)) s

/-- A range for each parameter. -/
structure Box where
  center : Params
  radius : Params
  radius_pos : ∀ k, 0 < radius k

/-- Three independent samples from the tent. -/
abbrev tents : Measure Params := Measure.pi fun _ => tent

theorem ae_tents : ∀ᵐ s ∂tents, ∀ k, |s k| ≤ 1 :=
  ae_all_iff.2 fun k => (Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 => tent) k).ae ae_tent

theorem integrable_tents {f : Params → ℝ} (hf : Continuous f) : Integrable f tents := by
  have cube : ∀ᵐ s ∂tents, s ∈ Set.Icc (-1) 1 := ae_tents.mono fun s hs => forall_and.1 fun k => abs_le.1 (hs k)
  exact Measure.restrict_eq_self_of_ae_mem cube ▸ hf.integrableOn_Icc

namespace Box

instance : Membership Params Box := ⟨fun box t => ∀ k, |t k - box.center k| ≤ box.radius k⟩

variable (box : Box) {f f' f'' : Params → ℝ}

/-- The point of the box with the coordinates `s ∈ [-1, 1]³`. -/
def point (s : Params) : Params := fun k => box.center k + box.radius k * s k

/-- The mean `Eₜ f` over the box. -/
def mean (f : Params → ℝ) : ℝ := ∫ s, f (box.point s) ∂tents

@[fun_prop] theorem continuous_point : Continuous box.point := by
  unfold point
  fun_prop

theorem point_mem {s : Params} (hs : ∀ k, |s k| ≤ 1) : box.point s ∈ box := fun k => by
  rw [point, add_sub_cancel_left, abs_mul, abs_of_pos (box.radius_pos k)]
  exact mul_le_of_le_one_right (box.radius_pos k).le (hs k)

theorem integrable (hf : Continuous f) : Integrable (fun s => f (box.point s)) tents :=
  integrable_tents (hf.comp box.continuous_point)

@[simp] theorem mean_const (a : ℝ) : box.mean (fun _ => a) = a := by simp [mean, integral_const]

theorem mean_const_mul (a : ℝ) (f : Params → ℝ) : box.mean (fun t => a * f t) = a * box.mean f := integral_const_mul _ _

theorem mean_add (hf : Continuous f) (hf' : Continuous f') : box.mean (fun t => f t + f' t) = box.mean f + box.mean f' :=
  integral_add (box.integrable hf) (box.integrable hf')

theorem mean_sub (hf : Continuous f) (hf' : Continuous f') : box.mean (fun t => f t - f' t) = box.mean f - box.mean f' :=
  integral_sub (box.integrable hf) (box.integrable hf')

theorem mean_sum {α : Type} (s : Finset α) {f : α → Params → ℝ} (hf : ∀ a, Continuous (f a)) :
    box.mean (fun t => ∑ a ∈ s, f a t) = ∑ a ∈ s, box.mean (f a) :=
  integral_finsetSum s fun a _ => box.integrable (hf a)

theorem mean_mono (hf : Continuous f) (hf' : Continuous f') (h : ∀ t ∈ box, f t ≤ f' t) : box.mean f ≤ box.mean f' :=
  integral_mono_ae (box.integrable hf) (box.integrable hf') (ae_tents.mono fun _ hs => h _ (box.point_mem hs))

theorem mean_ex {α : Type} (μ : Law α) {f : α → Params → ℝ} (hf : ∀ a, Continuous (f a)) :
    box.mean (fun t => μ.ex (f · t)) = μ.ex fun a => box.mean (f a) := by
  simp only [Law.ex_eq_sum_support, ← mean_const_mul]
  exact box.mean_sum _ fun a => continuous_const.mul (hf a)

theorem mean_mem {a b : ℝ} (hf : Continuous f) (h : ∀ t ∈ box, f t ∈ Set.Icc a b) : box.mean f ∈ Set.Icc a b :=
  ⟨(box.mean_const a).ge.trans (box.mean_mono continuous_const hf fun t mem => (h t mem).1),
    (box.mean_mono hf continuous_const fun t mem => (h t mem).2).trans_eq (box.mean_const b)⟩

theorem abs_mean_le (f : Params → ℝ) : |box.mean f| ≤ box.mean fun t => |f t| := abs_integral_le_integral_abs

/-- If `0 ≤ f ≤ M` on the box, then a second partial derivative of `f` has a mean of at most `2 M / radius²`. -/
theorem abs_mean_second_partial_le {k : Fin 3} {M : ℝ} (h : HasPartial k f f') (h' : HasPartial k f' f'')
    (cont : Continuous f'') (bound : ∀ t ∈ box, f t ∈ Set.Icc 0 M) : |box.mean f''| ≤ 2 * M / box.radius k ^ 2 := by
  have radius : 0 < box.radius k ^ 2 := pow_pos (box.radius_pos k) 2
  have chain {f f' : Params → ℝ} (h : HasPartial k f f') (s : Params) (a : ℝ) :
      HasDerivAt (fun a => f (box.point (update s k a))) (f' (box.point (update s k a)) * box.radius k) a := by
    have line (a : ℝ) : box.point (update s k a) = update (box.point s) k (box.center k + box.radius k * a) :=
      funext fun l => by by_cases e : l = k <;> simp [point, e]
    simpa only [line, mul_one, comp_def] using (h (box.point s) _).comp a (((hasDerivAt_id' a).const_mul _).const_add _)
  have line (s : Params) (hs : ∀ k, |s k| ≤ 1) : |∫ a, f'' (box.point (update s k a)) ∂tent| ≤ 2 * M / box.radius k ^ 2 := by
    have parts := integral_tent_second_derivative (chain h s) (fun a => (chain h' s a).mul_const _)
      (((cont.comp (box.continuous_point.comp (continuous_const.update k continuous_id))).mul continuous_const).mul
        continuous_const)
    have value (a : ℝ) (ha : |a| ≤ 1) : f (box.point (update s k a)) ∈ Set.Icc 0 M :=
      bound _ (box.point_mem fun l => by by_cases e : l = k <;> simp [e, ha, hs l])
    rw [integral_mul_const, integral_mul_const, mul_assoc, ← sq] at parts
    rw [le_div_iff₀ radius, ← abs_of_pos radius, ← abs_mul, parts, abs_le]
    obtain ⟨_, _⟩ := value 1 (by simp)
    obtain ⟨_, _⟩ := value 0 (by simp)
    obtain ⟨_, _⟩ := value (-1) (by simp)
    constructor <;> linarith
  rw [mean, integral_pi_update k (by fun_prop) (box.integrable cont)]
  simpa using norm_integral_le_of_norm_le_const (G := ℝ) (ae_tents.mono line)

end Box
end Forrelation
