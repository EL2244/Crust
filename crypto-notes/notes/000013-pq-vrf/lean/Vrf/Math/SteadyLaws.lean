import Vrf.Math.Steady
import Common.Threshold.Proof.Average
import Common.Threshold.Proof.Fixed
import Common.Tools.Calls
import Common.Tools.Product
import Common.Tools.Same
/-! # Laws of steady oracles, and of programs at fixed functions -/
noncomputable section
namespace Vrf.Math
open Classical Common Common.Subgaussian MeasureTheory
open scoped ENNReal
variable {Q α β γ ι : Type} {R : Q → Type}

section Fixed
variable (g : (x : Q) → R x)
@[simp] theorem fx_pure (a : α) : fixed g (pure a : Prog Q R α) = PMF.pure a := rfl
@[simp] theorem fx_bind (p : Prog Q R α) (k : α → Prog Q R β) :
    fixed g (p >>= k) = (fixed g p).bind fun a => fixed g (k a) := Threshold.Witness.fixed_bind g p k
@[simp] theorem fx_map (f : α → β) (p : Prog Q R α) : fixed g (f <$> p) = (fixed g p).map f :=
  Threshold.Witness.fixed_map g f p
@[simp] theorem fx_sample (p : PMF α) : fixed g (sample p : Prog Q R α) = p := PMF.bind_pure p
@[simp] theorem fx_call (x : Q) : fixed g (call x : Prog Q R (R x)) = PMF.pure (g x) := rfl
theorem fx_each {n : ℕ} (f : Fin n → Prog Q R α) : fixed g (each n f) = each n fun i => fixed g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, fx_bind, ih, fx_pure]; rfl
theorem pi_reindex {κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (P : ι → PMF β) :
    (pi fun j => P (e.symm j)).map (fun v i => v (e i)) = pi P := by
  ext z
  have := map_equiv_apply (pi fun j => P (e.symm j)) (Equiv.arrowCongr e.symm (Equiv.refl β)) z
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · simp only [pi_apply]
    exact (Fintype.prod_equiv e _ _ fun i => by simp).symm
theorem all_pmf [Fintype ι] (P : ι → PMF β) : all P = pi P := by
  rw [all, ← pi_eq_each]; exact pi_reindex _ P
@[simp] theorem fx_all [Fintype ι] (f : ι → Prog Q R β) : fixed g (all f) = pi fun i => fixed g (f i) := by
  rw [all, fx_map, fx_each, ← pi_eq_each]; exact pi_reindex _ fun i => fixed g (f i)
/-- The chance of a true result at fixed functions, as a mean. -/
theorem pr_fixed (p : Prog Q R Prop) : (Env.fixed g).Pr p = (mean (fixed g p) ind).toReal := by
  rw [Env.Pr, Env.law_fixed, mean_ind_true]
end Fixed

theorem mean_pi_one {κ : Type} [Fintype κ] (P : κ → PMF β) (j : κ) (f : β → ℝ≥0∞) :
    mean (pi P) (fun y => f (y j)) = mean (P j) f := by
  simpa using mean_pi_apart P j f (fun _ => 1) fun _ _ => rfl
theorem mean_pi_two {κ : Type} [Fintype κ] (P : κ → PMF β) {i j : κ} (h : i ≠ j) (f f' : β → ℝ≥0∞) :
    mean (pi P) (fun y => f (y i) * f' (y j)) = mean (P i) f * mean (P j) f' := by
  rw [mean_pi_apart P i f (fun y => f' (y j)) fun y b => by rw [Function.update_of_ne h.symm], mean_pi_one]

theorem calls_all [Fintype ι] {o : Q → Bool} {f : ι → Prog Q R β} {a : ℕ} (hf : ∀ i, (f i).Calls o a) :
    (all f).Calls o (Fintype.card ι * a) := (Prog.Calls.each fun _ => hf _).map

theorem law_table {Ω : Type} (ω : PMF Ω) (g : Ω → (x : Q) → R x) (p : Prog Q R α) :
    (Core.table ω g).law p = ω.bind fun w => fixed (g w) p := by
  have key (w : Ω) (p : Prog Q R α) :
      lawWith (fun x w => PMF.pure (g w x, w)) p w = (fixed (g w) p).map (·, w) := by
    induction p with
    | ret a => simp [lawWith, fixed, PMF.pure_map]
    | draw p f ih => simp only [lawWith, fixed, ih, PMF.map_bind]
    | ask x f ih => simp only [lawWith, fixed, PMF.pure_bind]; exact ih _
  refine congrArg ω.bind (funext fun w : Ω => ?_)
  refine (congrArg (PMF.map Prod.fst) (key w p)).trans ?_
  rw [PMF.map_comp]; exact PMF.map_id _

/-- An environment whose law is a mean over fixed functions is steady. -/
theorem steady_of_lintegral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → (x : Q) → R x)
    {E : Env Q R} (hm : ∀ p : Prog Q R Prop, Measurable fun w => fixed (g w) p True)
    (h : ∀ p : Prog Q R Prop, E.law p True = ∫⁻ w, fixed (g w) p True ∂μ) : Steady E := by
  intro ι _ p a c hc
  have int (p : Prog Q R Prop) : Integrable (fun w => (fixed (g w) p True).toReal) μ :=
    .of_bound (hm p).ennreal_toReal.aestronglyMeasurable 1 (.of_forall fun w => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _))
  have e (p : Prog Q R Prop) : E.Pr p = ∫ w, (fixed (g w) p True).toReal ∂μ := by
    rw [Env.Pr, h, integral_toReal (hm p).aemeasurable (.of_forall fun w => (PMF.apply_lt_top _ _))]
  simp only [e, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (int _).const_mul _]
  calc _ ≤ ∫ _, c ∂μ := integral_mono (integrable_finsetSum _ fun i _ => (int _).const_mul _) (integrable_const c) fun w => by
        simpa only [Env.Pr, Env.law_fixed] using hc (g w)
    _ = c := by simp

theorem steady_fixed (g : (x : Q) → R x) : Steady (Env.fixed g) := fun _ _ _ _ _ h => h g
theorem steady_table {Ω : Type} (ω : PMF Ω) (g : Ω → (x : Q) → R x) : Steady (Core.table ω g) := by
  let : MeasurableSpace Ω := ⊤
  refine steady_of_lintegral ω.toMeasure g (fun _ => measurable_from_top) fun p => ?_
  rw [law_table, PMF.bind_apply]
  have : ω.toMeasure = Measure.sum fun w => ω w • Measure.dirac w := by
    ext s hs
    rw [PMF.toMeasure_apply _ hs, Measure.sum_apply _ hs]
    exact tsum_congr fun w => by by_cases h : w ∈ s <;> simp [h]
  rw [this, lintegral_sum_measure]
  exact tsum_congr fun w => by simp
theorem steady_random [∀ x, Countable (R x)] (ν : (x : Q) → PMF (R x)) : Steady (Env.random ν) := by
  let (x : Q) : MeasurableSpace (R x) := ⊤
  have (x : Q) : DiscreteMeasurableSpace (R x) := ⟨fun _ => trivial⟩
  refine steady_of_lintegral (Threshold.Witness.drawn ν) id (fun p => Threshold.Witness.measurable_fixed p True) fun p => ?_
  rw [Env.law_random, Threshold.Witness.lazy_eq_lintegral]; rfl
theorem steady_claim : Steady.Claim := fun _ _ => ⟨steady_fixed, fun _ => steady_table, fun ν => steady_random ν⟩

namespace Steady
variable {E : Env Q R} (hE : Steady E)
include hE
theorem one {p : Prog Q R Prop} {c : ℝ} (h : ∀ g, (Env.fixed g).Pr p ≤ c) : E.Pr p ≤ c := by
  simpa using hE Unit (fun _ => p) (fun _ => 1) c (by simpa using h)
/-- A bound with up to five chances. -/
theorem five {p₁ p₂ p₃ p₄ p₅ : Prog Q R Prop} {a₁ a₂ a₃ a₄ a₅ c : ℝ}
    (h : ∀ g, a₁ * (Env.fixed g).Pr p₁ + a₂ * (Env.fixed g).Pr p₂ + a₃ * (Env.fixed g).Pr p₃ + a₄ * (Env.fixed g).Pr p₄ +
      a₅ * (Env.fixed g).Pr p₅ ≤ c) : a₁ * E.Pr p₁ + a₂ * E.Pr p₂ + a₃ * E.Pr p₃ + a₄ * E.Pr p₄ + a₅ * E.Pr p₅ ≤ c := by
  simpa [Fin.sum_univ_five] using hE (Fin 5) ![p₁, p₂, p₃, p₄, p₅] ![a₁, a₂, a₃, a₄, a₅] c (by simpa [Fin.sum_univ_five] using h)
theorem three {p₁ p₂ p₃ : Prog Q R Prop} {a₁ a₂ a₃ c : ℝ}
    (h : ∀ g, a₁ * (Env.fixed g).Pr p₁ + a₂ * (Env.fixed g).Pr p₂ + a₃ * (Env.fixed g).Pr p₃ ≤ c) :
    a₁ * E.Pr p₁ + a₂ * E.Pr p₂ + a₃ * E.Pr p₃ ≤ c := by
  simpa using hE.five (p₄ := p₁) (p₅ := p₁) (a₄ := 0) (a₅ := 0) fun g => by simpa using h g
theorem le {p q : Prog Q R Prop} {a c : ℝ} (h : ∀ g, (Env.fixed g).Pr p ≤ c + a * (Env.fixed g).Pr q) :
    E.Pr p ≤ c + a * E.Pr q := by
  have := hE.five (p₁ := p) (p₂ := q) (p₃ := p) (p₄ := p) (p₅ := p) (a₁ := 1) (a₂ := -a) (a₃ := 0) (a₄ := 0) (a₅ := 0) (c := c)
    fun g => by linarith [h g]
  linarith
theorem eq {p q : Prog Q R Prop} (h : ∀ g, fixed g p = fixed g q) : E.Pr p = E.Pr q := by
  have key {p q : Prog Q R Prop} (h : ∀ g, fixed g p = fixed g q) : E.Pr p ≤ E.Pr q := by
    simpa using hE.le (p := p) (q := q) (a := 1) (c := 0) fun g => by simp [pr_fixed, h g]
  exact le_antisymm (key h) (key fun g => (h g).symm)
theorem le_sum [Fintype ι] {p : Prog Q R Prop} {q : ι → Prog Q R Prop}
    (h : ∀ g, (Env.fixed g).Pr p ≤ ∑ i, (Env.fixed g).Pr (q i)) : E.Pr p ≤ ∑ i, E.Pr (q i) := by
  have := hE (Option ι) (fun o => o.elim p q) (fun o => o.elim 1 fun _ => -1) 0 fun g => by
    simpa [Fintype.sum_option] using h g
  simpa [Fintype.sum_option] using this
end Steady
end Vrf.Math
