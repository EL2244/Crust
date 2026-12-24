import PlantedClique.Gaussians.Experiments

/-!
# The rules for experiments with real random numbers

Here are the rules for means and probabilities, and for changing the order of the draws. Most are Mathlib's theorems on
integrals and on the Giry monad, under the names of the rules for a finite `Law`, and with their conditions of
measurability left to `fun_prop`.

Many proofs that two experiments have the same law finish with the tactic `flatten`, which is defined at the end.
-/

noncomputable section

namespace PlantedClique

open MeasureTheory

/-- Lets `simp (disch := fun_prop)` use the rules below. `simp` hands over a condition that has a default proof inside
the marker `autoParam`, which `fun_prop` would not look into. -/
macro_rules | `(tactic| fun_prop) => `(tactic| (unfold autoParam; fun_prop))

namespace Random

variable {α β γ ι : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [Fintype ι]

/-! ## Means -/

theorem ex_congr (μ : Random α) {φ ψ : α → ℝ} (h : ∀ a, φ a = ψ a) : μ.ex φ = μ.ex ψ := congrArg _ (funext h)

theorem ex_congr_ae {μ : Random α} {φ ψ : α → ℝ} (h : ∀ᵐ a ∂μ.toMeasure, φ a = ψ a) : μ.ex φ = μ.ex ψ :=
  integral_congr_ae h

@[simp] theorem ex_const (μ : Random α) (c : ℝ) : (μ.ex fun _ => c) = c := by simp [ex]

theorem ex_const_mul (μ : Random α) (c : ℝ) (φ : α → ℝ) : (μ.ex fun a => c * φ a) = c * μ.ex φ :=
  integral_const_mul c φ

theorem ex_mul_const (μ : Random α) (c : ℝ) (φ : α → ℝ) : (μ.ex fun a => φ a * c) = μ.ex φ * c :=
  integral_mul_const c φ

theorem ex_nonneg (μ : Random α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) : 0 ≤ μ.ex φ := integral_nonneg h

theorem abs_ex_le_const (μ : Random α) {φ : α → ℝ} {C : ℝ} (h : ∀ a, |φ a| ≤ C) : |μ.ex φ| ≤ C :=
  abs_integral_le_const h

theorem ex_pure (a : α) {φ : α → ℝ} (hφ : Measurable φ := by fun_prop) : (Random.pure a).ex φ = φ a :=
  integral_dirac' φ a hφ.stronglyMeasurable

theorem ex_map (μ : Random α) {f : α → β} {φ : β → ℝ} (hf : Measurable f := by fun_prop)
    (hφ : Measurable φ := by fun_prop) : (μ.map f).ex φ = μ.ex fun a => φ (f a) := by
  rw [ex, μ.toMeasure_map hf, integral_map hf.aemeasurable hφ.aestronglyMeasurable, ex]

/-- The mean over two draws can be taken one draw at a time. -/
theorem ex_bind (μ : Random α) {f : α → Random β} {φ : β → ℝ} (integrable : Integrable φ (μ.bind f).toMeasure)
    (hf : Measurable f := by fun_prop) (hφ : Measurable φ := by fun_prop) :
    (μ.bind f).ex φ = μ.ex fun a => (f a).ex φ := by
  rw [ex]
  rw [μ.toMeasure_bind hf] at integrable ⊢
  exact integral_bind (measurable_iff.1 hf) hφ integrable

theorem ex_bind_of_bounded (μ : Random α) {f : α → Random β} {φ : β → ℝ} {C : ℝ} (bounded : ∀ b, |φ b| ≤ C)
    (hf : Measurable f := by fun_prop) (hφ : Measurable φ := by fun_prop) :
    (μ.bind f).ex φ = μ.ex fun a => (f a).ex φ := μ.ex_bind (.of_bounded hφ bounded) hf hφ

/-! ## Probabilities -/

theorem pr_eq (μ : Random α) {E : α → Prop} [DecidablePred E] (hE : Measurable E := by fun_prop) :
    μ.pr E = μ.ex fun a => if E a then 1 else 0 := (integral_ite_one hE.setOf).symm

theorem pr_nonneg (μ : Random α) (E : α → Prop) : 0 ≤ μ.pr E := measureReal_nonneg

theorem pr_le_one (μ : Random α) (E : α → Prop) : μ.pr E ≤ 1 := measureReal_le_one

theorem abs_pr_le_one (μ : Random α) (E : α → Prop) : |μ.pr E| ≤ 1 :=
  (abs_of_nonneg (μ.pr_nonneg E)).trans_le (μ.pr_le_one E)

theorem pr_mono (μ : Random α) {E F : α → Prop} (h : ∀ a, E a → F a) : μ.pr E ≤ μ.pr F := measureReal_mono h

theorem pr_or_le (μ : Random α) (E F : α → Prop) : (μ.pr fun a => E a ∨ F a) ≤ μ.pr E + μ.pr F :=
  measureReal_union_le _ _

/-- What holds outside a rare event is likely. -/
theorem one_sub_le_pr {μ : Random α} {bad E : α → Prop} {δ : ℝ} (rare : μ.pr bad ≤ δ) (h : ∀ a, ¬bad a → E a) :
    1 - δ ≤ μ.pr E := by
  have always : (μ.pr fun _ => True) = 1 := probReal_univ
  linarith [μ.pr_mono (E := fun _ => True) fun a _ => or_iff_not_imp_left.2 (h a), μ.pr_or_le bad E]

theorem pr_exists_le (μ : Random α) (E : ι → α → Prop) : (μ.pr fun a => ∃ i, E i a) ≤ ∑ i, μ.pr (E i) :=
  measureReal_exists_le E

theorem pr_map (μ : Random α) {f : α → β} {E : β → Prop} (hf : Measurable f := by fun_prop)
    (hE : Measurable E := by fun_prop) : (μ.map f).pr E = μ.pr fun a => E (f a) := by
  rw [pr, μ.toMeasure_map hf]
  exact map_measureReal_apply hf hE.setOf

theorem pr_bind (μ : Random α) {f : α → Random β} {E : β → Prop} (hf : Measurable f := by fun_prop)
    (hE : Measurable E := by fun_prop) : (μ.bind f).pr E = μ.ex fun a => (f a).pr E := by
  classical
  simp only [pr_eq _ hE]
  exact μ.ex_bind_of_bounded (C := 1) (fun b => by split_ifs <;> simp) hf

/-- A distribution is determined by the probabilities of the measurable events. -/
theorem ext_pr {μ ν : Random α} (h : ∀ E, Measurable E → μ.pr E = ν.pr E) : μ = ν :=
  ext <| Measure.ext fun _ hs => (measureReal_eq_measureReal_iff).1 (h _ hs.mem)

/-! ## Events of probability 1 -/

theorem ae_pure {a : α} {E : α → Prop} (holds : E a) (hE : Measurable E := by fun_prop) :
    ∀ᵐ b ∂(Random.pure a).toMeasure, E b := (ae_dirac_iff hE.setOf).2 holds

theorem ae_map {μ : Random α} {f : α → β} {E : β → Prop} (hf : Measurable f := by fun_prop)
    (hE : Measurable E := by fun_prop) : (∀ᵐ b ∂(μ.map f).toMeasure, E b) ↔ ∀ᵐ a ∂μ.toMeasure, E (f a) := by
  rw [μ.toMeasure_map hf, ae_map_iff hf.aemeasurable hE.setOf]

theorem ae_map_of {μ : Random α} {φ : α → β} {E : β → Prop} (h : ∀ᵐ a ∂μ.toMeasure, E (φ a))
    (hφ : Measurable φ := by fun_prop) (hE : Measurable E := by fun_prop) : ∀ᵐ b ∂(μ.map φ).toMeasure, E b :=
  (ae_map hφ hE).2 h

theorem ae_bind {μ : Random α} {f : α → Random β} {E : β → Prop} (h : ∀ᵐ a ∂μ.toMeasure, ∀ᵐ b ∂(f a).toMeasure, E b)
    (hf : Measurable f := by fun_prop) (hE : Measurable E := by fun_prop) : ∀ᵐ b ∂(μ.bind f).toMeasure, E b := by
  rw [μ.toMeasure_bind hf]
  exact Measure.ae_comp_of_ae_ae (κ := kernel hf) hE.setOf h

theorem ae_prod {μ : Random α} {ν : Random β} {E : α → Prop} {F : β → Prop} (first : ∀ᵐ a ∂μ.toMeasure, E a)
    (second : ∀ᵐ b ∂ν.toMeasure, F b) : ∀ᵐ p ∂(μ.prod ν).toMeasure, E p.1 ∧ F p.2 :=
  (Measure.quasiMeasurePreserving_fst.ae first).and (Measure.quasiMeasurePreserving_snd.ae second)

theorem pr_not_eq_zero {μ : Random α} {E : α → Prop} (h : ∀ᵐ a ∂μ.toMeasure, E a) : (μ.pr fun a => ¬E a) = 0 := by
  rw [pr, measureReal_eq_zero_iff, ae_iff.1 h]

theorem pr_mono_ae {μ : Random α} {E F : α → Prop} (h : ∀ᵐ a ∂μ.toMeasure, E a → F a) : μ.pr E ≤ μ.pr F :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-! ## Rearranging an experiment -/

theorem bind_congr (μ : Random α) {f g : α → Random β} (h : ∀ a, f a = g a) : μ.bind f = μ.bind g :=
  congrArg _ (funext h)

theorem bind_congr_ae {μ : Random α} {f g : α → Random β} (h : ∀ᵐ a ∂μ.toMeasure, f a = g a)
    (hf : Measurable f := by fun_prop) (hg : Measurable g := by fun_prop) : μ.bind f = μ.bind g := ext <| by
  rw [μ.toMeasure_bind hf, μ.toMeasure_bind hg]
  exact Measure.bind_congr_right (h.mono fun _ => congrArg ProbabilityMeasure.toMeasure)

theorem pure_bind (a : α) {f : α → Random β} (hf : Measurable f := by fun_prop) : (Random.pure a).bind f = f a :=
  ext ((toMeasure_bind _ hf).trans (Measure.dirac_bind (measurable_iff.1 hf) a))

@[simp] theorem bind_pure (μ : Random α) : (μ.bind fun a => .pure a) = μ :=
  ext (μ.toMeasure_bind.trans Measure.bind_dirac)

@[simp] theorem bind_const (μ : Random α) (ν : Random β) : (μ.bind fun _ => ν) = ν :=
  ext (by simp [μ.toMeasure_bind measurable_const])

theorem bind_bind (μ : Random α) {f : α → Random β} {g : β → Random γ} (hf : Measurable f := by fun_prop)
    (hg : Measurable g := by fun_prop) : (μ.bind f).bind g = μ.bind fun a => (f a).bind g := ext <| by
  rw [μ.toMeasure_bind (f := fun a => (f a).bind g)]
  simp only [toMeasure_bind _ hg, toMeasure_bind _ hf]
  exact Measure.bind_bind (kernel hf).aemeasurable (kernel hg).aemeasurable

/-- Independent draws can be made in either order. -/
theorem bind_comm (μ : Random α) (ν : Random β) {f : α → β → Random γ}
    (hf : Measurable fun p : α × β => f p.1 p.2 := by fun_prop) :
    (μ.bind fun a => ν.bind fun b => f a b) = ν.bind fun b => μ.bind fun a => f a b := ext_pr fun E hE => by
  simp (disch := fun_prop) only [pr_bind]
  exact integral_integral_swap (.of_bounded (by fun_prop) fun _ => abs_pr_le_one _ _)

@[simp] theorem map_id (μ : Random α) : (μ.map fun a => a) = μ := μ.bind_pure

theorem map_bind (μ : Random α) {f : α → β} {g : β → Random γ} (hf : Measurable f := by fun_prop)
    (hg : Measurable g := by fun_prop) : (μ.map f).bind g = μ.bind fun a => g (f a) :=
  (μ.bind_bind (measurable_pure hf) hg).trans (μ.bind_congr fun _ => pure_bind _ hg)

theorem bind_map (μ : Random α) {f : α → Random β} {g : β → γ} (hf : Measurable f := by fun_prop)
    (hg : Measurable g := by fun_prop) : (μ.bind f).map g = μ.bind fun a => (f a).map g :=
  μ.bind_bind hf (measurable_pure hg)

theorem map_map (μ : Random α) {f : α → β} {g : β → γ} (hf : Measurable f := by fun_prop)
    (hg : Measurable g := by fun_prop) : (μ.map f).map g = μ.map fun a => g (f a) :=
  μ.map_bind hf (measurable_pure hg)

/-- Two random variables with the same law can replace each other in an experiment. -/
theorem bind_of_map_eq {Ω : Type} [MeasurableSpace Ω] {μ : Random α} {ν : Random β} {X : α → γ} {Y : β → γ}
    (same : μ.map X = ν.map Y) (f : γ → Random Ω) (hX : Measurable X := by fun_prop) (hY : Measurable Y := by fun_prop)
    (hf : Measurable f := by fun_prop) : (μ.bind fun a => f (X a)) = ν.bind fun b => f (Y b) := by
  rw [← μ.map_bind hX hf, same, ν.map_bind hY hf]

/-! ## Independent samples -/

/-- Two independent samples can be drawn one after the other. -/
theorem prod_eq (μ : Random α) (ν : Random β) : μ.prod ν = μ.bind fun a => ν.map fun b => (a, b) := ext <| by
  rw [toMeasure_prod, μ.toMeasure_bind, Measure.prod_def]
  simp only [ν.toMeasure_map measurable_prodMk_left]

theorem prod_eq_symm (μ : Random α) (ν : Random β) : μ.prod ν = ν.bind fun b => μ.map fun a => (a, b) :=
  (μ.prod_eq ν).trans (μ.bind_comm ν)

/-- Fubini's theorem. -/
theorem ex_prod {μ : Random α} {ν : Random β} {f : α × β → ℝ} (integrable : Integrable f (μ.prod ν).toMeasure) :
    (μ.prod ν).ex f = μ.ex fun a => ν.ex fun b => f (a, b) := integral_prod f integrable

theorem ex_prod_symm {μ : Random α} {ν : Random β} {f : α × β → ℝ} (integrable : Integrable f (μ.prod ν).toMeasure) :
    (μ.prod ν).ex f = ν.ex fun b => μ.ex fun a => f (a, b) := integral_prod_symm f integrable

/-- Independent experiments of two draws each can make all their first draws first. -/
theorem pi_bind (μ : ι → Random α) {f : ι → α → Random β} (hf : ∀ i, Measurable (f i) := by fun_prop) :
    (pi fun i => (μ i).bind (f i)) = (pi μ).bind fun x => pi fun i => f i (x i) := ext <| Measure.pi_eq fun s hs => by
  -- It is enough to compare the probabilities of boxes, and these are products.
  have box (ν : ι → Random β) : (pi ν).pr (· ∈ Set.univ.pi s) = ∏ i, (ν i).pr (· ∈ s i) :=
    (congrArg ENNReal.toReal (Measure.pi_pi _ s)).trans (ENNReal.toReal_prod _ _)
  have same : ((pi μ).bind fun x => pi fun i => f i (x i)).pr (· ∈ Set.univ.pi s)
      = (pi fun i => (μ i).bind (f i)).pr (· ∈ Set.univ.pi s) := by
    rw [pr_bind (hE := (MeasurableSet.univ_pi hs).mem)]
    simp only [box, fun i => (μ i).pr_bind (hf i) (hs i).mem]
    exact integral_fintype_prod_eq_prod fun i a => (f i a).pr (· ∈ s i)
  exact ((measureReal_eq_measureReal_iff).1 same).trans (Measure.pi_pi _ s)

theorem pi_map (μ : ι → Random α) {f : ι → α → β} (hf : ∀ i, Measurable (f i) := by fun_prop) :
    (pi fun i => (μ i).map (f i)) = (pi μ).map fun x i => f i (x i) := ext <| by
  simp (disch := fun_prop) only [toMeasure_pi, toMeasure_map]
  exact (Measure.pi_map_pi fun i => (hf i).aemeasurable).symm

theorem pi_map_apply (μ : ι → Random α) (i : ι) : ((pi μ).map fun x => x i) = μ i :=
  ext ((toMeasure_map _ (measurable_pi_apply i)).trans (measurePreserving_eval _ i).map_eq)

/-- The union bound over independent samples. -/
theorem pr_iid_exists_le {μ : Random α} {E : α → Prop} {B : ℝ} (rare : μ.pr E ≤ B) (hE : Measurable E := by fun_prop) :
    ((μ.iid ι).pr fun x => ∃ i, E (x i)) ≤ Fintype.card ι * B := by
  refine (pr_exists_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun i _ => ?_).trans_eq (nsmul_eq_mul _ _))
  rwa [← pr_map _ (measurable_pi_apply i) hE, pi_map_apply]

theorem ae_pi {μ : ι → Random α} {E : ι → α → Prop} (h : ∀ i, ∀ᵐ a ∂(μ i).toMeasure, E i a) :
    ∀ᵐ x ∂(pi μ).toMeasure, ∀ i, E i (x i) := Measure.ae_pi_le_pi (Filter.eventually_pi h)

end Random

/-- Writes each experiment as one chain of draws `μ.bind fun a => (ν a).bind fun b => … .pure _`, and drops the draws
that are not used. -/
macro "flatten" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp (disch := fun_prop) only
  [Random.map, Random.prod_eq, Random.bind_bind, Random.pure_bind, Random.bind_const] $(loc)?)

end PlantedClique
