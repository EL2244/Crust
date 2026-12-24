import Shared.Probability.Measure.Pi

/-!
# Integrability from growth

Against a measure with all exponential moments, such as a Gaussian, a measurable function of at most exponential growth
is integrable. `fun_prop` checks the growth of a formula, and `integrable_by_growth` proves it integrable.
-/

noncomputable section

open MeasureTheory Real
open scoped Matrix

variable {E F G ι κ : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]

/-- `f` grows at most linearly. -/
@[fun_prop] def LinearGrowth (f : E → F) : Prop := ∃ C ≥ 0, ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖)

/-- `f` grows at most exponentially. -/
@[fun_prop] def ExpGrowth (f : E → ℝ) : Prop := ∃ C ≥ 0, ∀ x, |f x| ≤ exp (C * (1 + ‖x‖))

namespace LinearGrowth

variable {f g : E → F}

theorem of_le {g : E → G} (hf : LinearGrowth f) {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, ‖g x‖ ≤ K * ‖f x‖) : LinearGrowth g :=
  hf.elim fun C hC => ⟨K * C, mul_nonneg hK hC.1, fun x =>
    (h x).trans ((mul_le_mul_of_nonneg_left (hC.2 x) hK).trans_eq (mul_assoc _ _ _).symm)⟩

theorem of_le_add {H : Type*} [SeminormedAddCommGroup H] {g : E → G} {u : E → H} (hf : LinearGrowth f) (hg : LinearGrowth g)
    (h : ∀ x, ‖u x‖ ≤ ‖f x‖ + ‖g x‖) : LinearGrowth u := by
  obtain ⟨C, C0, hC⟩ := hf
  obtain ⟨D, D0, hD⟩ := hg
  exact ⟨C + D, add_nonneg C0 D0, fun x => by linarith [h x, hC x, hD x]⟩

@[fun_prop] protected theorem id : LinearGrowth fun x : E => x := ⟨1, zero_le_one, by simp⟩
@[fun_prop] theorem const (c : F) : LinearGrowth fun _ : E => c :=
  ⟨‖c‖, norm_nonneg c, fun _ => le_mul_of_one_le_right (norm_nonneg c) (by simp)⟩
@[fun_prop] theorem comp {g : F → G} (hg : LinearGrowth g) (hf : LinearGrowth f) : LinearGrowth fun x => g (f x) := by
  obtain ⟨C, C0, hC⟩ := hf
  obtain ⟨D, D0, hD⟩ := hg
  exact ⟨D * (1 + C), by positivity, fun x => (hD _).trans (by nlinarith [hC x, norm_nonneg x])⟩
@[fun_prop] theorem apply [Fintype ι] (i : ι) : LinearGrowth fun x : ι → F => x i :=
  LinearGrowth.id.of_le zero_le_one fun x => by simpa using norm_le_pi_norm x i
@[fun_prop] theorem fst {f : E → F × G} (hf : LinearGrowth f) : LinearGrowth fun x => (f x).1 :=
  hf.of_le zero_le_one fun x => (norm_fst_le (f x)).trans_eq (one_mul _).symm
@[fun_prop] theorem snd {f : E → F × G} (hf : LinearGrowth f) : LinearGrowth fun x => (f x).2 :=
  hf.of_le zero_le_one fun x => (norm_snd_le (f x)).trans_eq (one_mul _).symm
@[fun_prop] theorem prodMk {g : E → G} (hf : LinearGrowth f) (hg : LinearGrowth g) : LinearGrowth fun x => (f x, g x) :=
  hf.of_le_add hg fun _ => max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
@[fun_prop] protected theorem pi [Fintype ι] (f : E → ι → F) (h : ∀ i, LinearGrowth fun x => f x i) :
    LinearGrowth fun x i => f x i := by
  choose C C0 hC using h
  have total : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => C0 i
  exact ⟨_, total, fun x => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (hC i x).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => C0 i) (Finset.mem_univ i)) (by positivity))⟩
@[fun_prop] theorem add (hf : LinearGrowth f) (hg : LinearGrowth g) : LinearGrowth fun x => f x + g x :=
  hf.of_le_add hg fun _ => norm_add_le _ _
@[fun_prop] theorem sub (hf : LinearGrowth f) (hg : LinearGrowth g) : LinearGrowth fun x => f x - g x :=
  hf.of_le_add hg fun _ => norm_sub_le _ _
@[fun_prop] theorem neg (hf : LinearGrowth f) : LinearGrowth fun x => -f x := hf.of_le zero_le_one (by simp)
@[fun_prop] theorem sum {f : ι → E → F} (s : Finset ι) (h : ∀ i, LinearGrowth (f i)) : LinearGrowth fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i).add ih
@[fun_prop] theorem smul [NormedSpace ℝ F] (hf : LinearGrowth f) (c : ℝ) : LinearGrowth fun x => c • f x :=
  hf.of_le (norm_nonneg c) fun _ => (norm_smul _ _).le

variable {f : E → ℝ} [Fintype ι] {u : E → ι → ℝ}

@[fun_prop] theorem const_mul (hf : LinearGrowth f) (c : ℝ) : LinearGrowth fun x => c * f x := hf.smul c
@[fun_prop] theorem mul_const (hf : LinearGrowth f) (c : ℝ) : LinearGrowth fun x => f x * c := by
  simpa only [mul_comm c] using hf.const_mul c
@[fun_prop] theorem div_const (hf : LinearGrowth f) (c : ℝ) : LinearGrowth fun x => f x / c := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹
@[fun_prop] protected theorem abs (hf : LinearGrowth f) : LinearGrowth fun x => |f x| := hf.of_le zero_le_one (by simp)
@[fun_prop] theorem const_dotProduct (hu : LinearGrowth u) (a : ι → ℝ) : LinearGrowth fun x => a ⬝ᵥ u x :=
  sum _ fun i => ((apply i).comp hu).const_mul _
@[fun_prop] theorem dotProduct_const (hu : LinearGrowth u) (a : ι → ℝ) : LinearGrowth fun x => u x ⬝ᵥ a :=
  sum _ fun i => ((apply i).comp hu).mul_const _
@[fun_prop] theorem mulVec [Fintype κ] (hu : LinearGrowth u) (A : Matrix κ ι ℝ) : LinearGrowth fun x => A *ᵥ u x :=
  .pi _ fun k => hu.const_dotProduct (A k)
@[fun_prop] theorem update [DecidableEq ι] (hu : LinearGrowth u) (i : ι) (hf : LinearGrowth f) :
    LinearGrowth fun x => Function.update (u x) i (f x) :=
  .pi _ fun j => by
    rcases eq_or_ne j i with rfl | h
    · simpa using hf
    · simpa [h] using (apply j).comp hu

end LinearGrowth

namespace ExpGrowth

variable {f g : E → ℝ}

theorem of_le (hf : ExpGrowth f) (h : ∀ x, |g x| ≤ f x) : ExpGrowth g :=
  hf.imp fun _ hC => ⟨hC.1, fun x => ((h x).trans (le_abs_self _)).trans (hC.2 x)⟩

@[fun_prop] theorem _root_.LinearGrowth.expGrowth (hf : LinearGrowth f) : ExpGrowth f :=
  hf.imp fun _ hC => ⟨hC.1, fun x => (hC.2 x).trans ((lt_add_one _).le.trans (add_one_le_exp _))⟩
@[fun_prop] protected theorem exp (hf : LinearGrowth f) : ExpGrowth fun x => exp (f x) :=
  hf.imp fun _ hC => ⟨hC.1, fun x => (abs_exp _).trans_le (exp_le_exp.2 ((le_abs_self _).trans (hC.2 x)))⟩
@[fun_prop] protected theorem id : ExpGrowth fun x : ℝ => x := LinearGrowth.id.expGrowth
@[fun_prop] theorem const (c : ℝ) : ExpGrowth fun _ : E => c := (LinearGrowth.const c).expGrowth
@[fun_prop] theorem apply [Fintype ι] (i : ι) : ExpGrowth fun x : ι → ℝ => x i := (LinearGrowth.apply i).expGrowth
theorem of_bounded {C : ℝ} (h : ∀ x, |f x| ≤ C) : ExpGrowth f := (const C).of_le h
@[fun_prop] theorem comp {g : F → ℝ} {f : E → F} (hg : ExpGrowth g) (hf : LinearGrowth f) : ExpGrowth fun x => g (f x) := by
  obtain ⟨C, C0, hC⟩ := hf
  obtain ⟨D, D0, hD⟩ := hg
  exact ⟨D * (1 + C), by positivity, fun x => (hD _).trans (exp_le_exp.2 (by nlinarith [hC x, norm_nonneg x]))⟩
@[fun_prop] theorem mul (hf : ExpGrowth f) (hg : ExpGrowth g) : ExpGrowth fun x => f x * g x := by
  obtain ⟨C, C0, hC⟩ := hf
  obtain ⟨D, D0, hD⟩ := hg
  refine ⟨C + D, add_nonneg C0 D0, fun x => ?_⟩
  rw [abs_mul, add_mul, exp_add]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) (exp_pos _).le
theorem abs_add_abs (hf : ExpGrowth f) (hg : ExpGrowth g) : ExpGrowth fun x => |f x| + |g x| := by
  obtain ⟨C, C0, hC⟩ := hf
  obtain ⟨D, D0, hD⟩ := hg
  refine ((const 2).mul (g := fun x : E => exp ((C + D) * (1 + ‖x‖))) ⟨_, add_nonneg C0 D0, fun _ => (abs_exp _).le⟩).of_le fun x => ?_
  rw [abs_of_nonneg (by positivity), two_mul]
  exact add_le_add ((hC x).trans (exp_le_exp.2 (by nlinarith [norm_nonneg x])))
    ((hD x).trans (exp_le_exp.2 (by nlinarith [norm_nonneg x])))
@[fun_prop] theorem add (hf : ExpGrowth f) (hg : ExpGrowth g) : ExpGrowth fun x => f x + g x :=
  (hf.abs_add_abs hg).of_le fun _ => abs_add_le _ _
@[fun_prop] theorem sub (hf : ExpGrowth f) (hg : ExpGrowth g) : ExpGrowth fun x => f x - g x :=
  (hf.abs_add_abs hg).of_le fun _ => abs_sub _ _
@[fun_prop] theorem neg (hf : ExpGrowth f) : ExpGrowth fun x => -f x := by simpa using (const 0).sub hf
@[fun_prop] protected theorem abs (hf : ExpGrowth f) : ExpGrowth fun x => |f x| := by simpa using hf.abs_add_abs (const 0)
@[fun_prop] theorem div_const (hf : ExpGrowth f) (c : ℝ) : ExpGrowth fun x => f x / c := by
  simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)
@[fun_prop] protected theorem ite {p : E → Prop} {_ : DecidablePred p} (hf : ExpGrowth f) (hg : ExpGrowth g) :
    ExpGrowth fun x => if p x then f x else g x :=
  (hf.abs_add_abs hg).of_le fun _ => by split_ifs <;> simp
@[fun_prop] protected theorem max (hf : ExpGrowth f) (hg : ExpGrowth g) : ExpGrowth fun x => max (f x) (g x) := by
  simpa only [max_def] using hg.ite hf
@[fun_prop] protected theorem min (hf : ExpGrowth f) (hg : ExpGrowth g) : ExpGrowth fun x => min (f x) (g x) := by
  simpa only [min_def] using hf.ite hg
@[fun_prop] protected theorem cos : ExpGrowth fun x => cos (f x) := of_bounded fun _ => abs_cos_le_one _
@[fun_prop] protected theorem sin : ExpGrowth fun x => sin (f x) := of_bounded fun _ => abs_sin_le_one _
@[fun_prop] theorem sum {f : ι → E → ℝ} (s : Finset ι) (h : ∀ i, ExpGrowth (f i)) : ExpGrowth fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i).add ih
@[fun_prop] theorem prod {f : ι → E → ℝ} (s : Finset ι) (h : ∀ i, ExpGrowth (f i)) : ExpGrowth fun x => ∏ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => exact const 1
  | cons i s _ ih => simpa only [Finset.prod_cons] using (h i).mul ih
@[fun_prop] theorem pow (hf : ExpGrowth f) (n : ℕ) : ExpGrowth fun x => f x ^ n := by
  simpa using prod (Finset.range n) fun _ => hf
@[fun_prop] protected theorem dotProduct [Fintype ι] {u v : E → ι → ℝ} (hu : LinearGrowth u) (hv : LinearGrowth v) :
    ExpGrowth fun x => u x ⬝ᵥ v x :=
  sum _ fun i => ((LinearGrowth.apply i).comp hu).expGrowth.mul ((LinearGrowth.apply i).comp hv).expGrowth

end ExpGrowth

namespace MeasureTheory

variable [MeasurableSpace E] [MeasurableSpace F]

/-- All exponential moments of the norm are finite. -/
class HasExpMoments (μ : Measure E) : Prop where
  measurable_norm : Measurable fun x : E => ‖x‖
  integrable (C : ℝ) : 0 ≤ C → Integrable (fun x => exp (C * ‖x‖)) μ

variable {μ : Measure E} [hμ : HasExpMoments μ]

theorem integrable_of_expGrowth {f : E → ℝ} (mf : Measurable f) (hf : ExpGrowth f) : Integrable f μ :=
  hf.elim fun C hC => ((hμ.integrable C hC.1).const_mul (exp C)).of_abs_le mf fun x => by
    simpa only [mul_add, mul_one, exp_add] using hC.2 x

instance HasExpMoments.prod {ν : Measure F} [SFinite ν] [hν : HasExpMoments ν] : HasExpMoments (μ.prod ν) := by
  have norm : Measurable fun p : E × F => ‖p‖ :=
    (hμ.measurable_norm.comp measurable_fst).max (hν.measurable_norm.comp measurable_snd)
  refine ⟨norm, fun C h => ((hμ.integrable C h).mul_prod (hν.integrable C h)).of_abs_le (norm.const_mul C).exp fun p => ?_⟩
  rw [abs_exp, ← exp_add, ← mul_add]
  exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)) h)

instance HasExpMoments.pi [Fintype ι] [IsProbabilityMeasure μ] : HasExpMoments (Measure.pi fun _ : ι => μ) := by
  have each (i : ι) : Measurable fun x : ι → E => ‖x i‖ := hμ.measurable_norm.comp (measurable_pi_apply i)
  have norm : Measurable fun x : ι → E => ‖x‖ := measurable_of_Iic fun c => by
    rcases lt_or_ge c 0 with h | h
    · simp [Set.preimage, (h.trans_le (norm_nonneg _)).not_ge]
    · simpa only [Set.preimage, Set.mem_Iic, pi_norm_le_iff_of_nonneg h] using
        (Measurable.forall fun i => (each i).le' (measurable_const (a := c))).setOf
  refine ⟨norm, fun C h =>
    (Integrable.fintype_prod fun _ : ι => hμ.integrable C h).of_abs_le (norm.const_mul C).exp fun x => ?_⟩
  rw [abs_exp, ← exp_sum, ← Finset.mul_sum]
  exact exp_le_exp.2 (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    Finset.single_le_sum (fun j _ => norm_nonneg (x j)) (Finset.mem_univ i)) h)

/-- Proves that a formula of at most exponential growth is integrable against a Gaussian. -/
macro "integrable_by_growth" : tactic => `(tactic| (refine MeasureTheory.integrable_of_expGrowth ?_ ?_ <;> fun_prop))

end MeasureTheory
