import PlantedClique.Gaussians.Random

/-!
# Functions that are small on average

An error term is handled through a bound on the mean of its absolute value. These bounds follow the shape of the term
and of the experiment, and they carry the proof of integrability along.
-/

noncomputable section

namespace PlantedClique.Random

open Finset MeasureTheory

variable {α β ι Ω : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Random α} {f g : α → ℝ} {B C : ℝ}

/-! ## A finite draw next to a real one -/

theorem integrable_law_ex (ν : Law Ω) {f : Ω → α → ℝ} (h : ∀ ω, Integrable (f ω) μ.toMeasure) :
    Integrable (fun a => ν.ex fun ω => f ω a) μ.toMeasure := by
  simp only [Law.ex_eq_sum_support]
  exact integrable_finsetSum _ fun ω _ => (h ω).const_mul _

/-- A mean over a finite `Law` can be exchanged with a mean over real random numbers. -/
theorem law_ex_comm (ν : Law Ω) {f : Ω → α → ℝ} (h : ∀ ω ∈ ν.support, Integrable (f ω) μ.toMeasure) :
    (ν.ex fun ω => μ.ex (f ω)) = μ.ex fun a => ν.ex fun ω => f ω a := by
  simp only [ex, Law.ex_eq_sum_support, integral_finsetSum _ fun ω mem => (h ω mem).const_mul (ν.mass ω),
    integral_const_mul]

/-! ## Bounds on average -/

/-- The mean of `|f|` exists and is at most `B`. -/
structure MeanLE (μ : Random α) (f : α → ℝ) (B : ℝ) : Prop where
  measurable : Measurable f
  integrable : Integrable f μ.toMeasure
  le : (μ.ex fun a => |f a|) ≤ B

namespace MeanLE

theorem nonneg (h : μ.MeanLE f B) : 0 ≤ B := (μ.ex_nonneg fun _ => abs_nonneg _).trans h.le

theorem mono (h : μ.MeanLE f B) (le : B ≤ C) : μ.MeanLE f C := ⟨h.measurable, h.integrable, h.le.trans le⟩

theorem abs_ex_le (h : μ.MeanLE f B) : |μ.ex f| ≤ B := abs_integral_le_integral_abs.trans h.le

/-- Functions that are close on average have close means. If neither mean exists, then both count as 0. -/
theorem abs_ex_sub_le (h : μ.MeanLE (fun a => f a - g a) B) : |μ.ex f - μ.ex g| ≤ B := by
  by_cases hg : Integrable g μ.toMeasure
  · exact (congrArg _ (integral_sub ((h.integrable.add hg).congr_fun (by simp)) hg)).ge.trans h.abs_ex_le
  · have hf : ¬Integrable f μ.toMeasure := fun hf => hg ((hf.sub h.integrable).congr_fun (by simp))
    simpa [ex, integral_undef hf, integral_undef hg] using h.nonneg

/-- Markov's inequality. -/
theorem markov {c : ℝ} {E : α → Prop} (h : μ.MeanLE f B) (pos : 0 < c) (large : ∀ a, E a → c ≤ f a) :
    μ.pr E ≤ B / c :=
  (le_div_iff₀' pos).2 <| calc
    c * μ.pr E ≤ c * μ.pr (c ≤ |f ·|) := by gcongr; exact μ.pr_mono fun a happens => le_abs.2 (.inl (large a happens))
    _ ≤ μ.ex fun a => |f a| := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => abs_nonneg _) h.integrable.abs c
    _ ≤ B := h.le

/-! ## Rules that follow the shape of the term -/

theorem of_nonneg (integrable : Integrable f μ.toMeasure) (nonneg : ∀ a, 0 ≤ f a) (le : μ.ex f ≤ B)
    (hf : Measurable f := by fun_prop) : μ.MeanLE f B :=
  ⟨hf, integrable, (μ.ex_congr fun a => abs_of_nonneg (nonneg a)).trans_le le⟩

theorem of_le (h : μ.MeanLE g B) (le : ∀ᵐ a ∂μ.toMeasure, |f a| ≤ g a) (hf : Measurable f := by fun_prop) :
    μ.MeanLE f B :=
  have integrable := h.integrable.mono' hf.aestronglyMeasurable le
  ⟨hf, integrable, (integral_mono_ae integrable.abs h.integrable le).trans ((le_abs_self _).trans h.abs_ex_le)⟩

theorem congr (h : μ.MeanLE g B) (same : ∀ᵐ a ∂μ.toMeasure, f a = g a) (hf : Measurable f := by fun_prop) :
    μ.MeanLE f B :=
  ⟨hf, h.integrable.congr (same.mono fun _ => Eq.symm), (ex_congr_ae (same.mono fun _ => congrArg abs)).trans_le h.le⟩

theorem const (nonneg : 0 ≤ B) : μ.MeanLE (fun _ => B) B :=
  of_nonneg (integrable_const B) (fun _ => nonneg) (μ.ex_const B).le

theorem of_bounded (le : ∀ᵐ a ∂μ.toMeasure, |f a| ≤ B) (hf : Measurable f := by fun_prop) : μ.MeanLE f B :=
  have integrable := Integrable.of_bound hf.aestronglyMeasurable B le
  ⟨hf, integrable, (integral_mono_ae integrable.abs (integrable_const B) le).trans (μ.ex_const B).le⟩

/-- A bound on a probability is a bound on a mean. -/
theorem indicator {E : α → Prop} [DecidablePred E] (rare : μ.pr E ≤ B) (hE : Measurable E := by fun_prop) :
    μ.MeanLE (fun a => if E a then 1 else 0) B :=
  of_nonneg (.of_bounded (C := 1) (by fun_prop) fun a => by split_ifs <;> simp) (fun _ => by positivity)
    ((μ.pr_eq hE).ge.trans rare)

protected theorem abs (h : μ.MeanLE f B) : μ.MeanLE (fun a => |f a|) B :=
  of_nonneg h.integrable.abs (fun _ => abs_nonneg _) h.le h.measurable.abs

theorem add (hf : μ.MeanLE f B) (hg : μ.MeanLE g C) : μ.MeanLE (fun a => f a + g a) (B + C) := by
  refine ⟨hf.measurable.add hg.measurable, hf.integrable.add hg.integrable, ?_⟩
  calc (μ.ex fun a => |f a + g a|) ≤ μ.ex fun a => |f a| + |g a| :=
        integral_mono (hf.integrable.add hg.integrable).abs (hf.integrable.abs.add hg.integrable.abs)
          fun _ => abs_add_le _ _
    _ = (μ.ex fun a => |f a|) + μ.ex fun a => |g a| := integral_add hf.integrable.abs hg.integrable.abs
    _ ≤ B + C := add_le_add hf.le hg.le

theorem const_mul (h : μ.MeanLE f B) {c : ℝ} (nonneg : 0 ≤ c) : μ.MeanLE (fun a => c * f a) (c * B) :=
  ⟨measurable_const.mul h.measurable, h.integrable.const_mul c, by
    simpa only [abs_mul, abs_of_nonneg nonneg, ex_const_mul] using mul_le_mul_of_nonneg_left h.le nonneg⟩

theorem bounded_mul (h : μ.MeanLE f B) (bounded : ∀ a, |g a| ≤ 1) (hg : Measurable g := by fun_prop) :
    μ.MeanLE (fun a => g a * f a) B :=
  h.abs.of_le (ae_of_all _ fun a => (abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) (bounded a)))
    (hg.mul h.measurable)

theorem sum (s : Finset ι) {f : ι → α → ℝ} {B : ι → ℝ} (h : ∀ i ∈ s, μ.MeanLE (f i) (B i)) :
    μ.MeanLE (fun a => ∑ i ∈ s, f i a) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const le_rfl
  | insert i s hi ih =>
    simpa only [sum_insert hi] using (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem law_ex (ν : Law Ω) {f : Ω → α → ℝ} (h : ∀ ω ∈ ν.support, μ.MeanLE (f ω) B) :
    μ.MeanLE (fun a => ν.ex fun ω => f ω a) B := by
  simpa only [← Law.ex_eq_sum_support, Law.ex_const] using
    sum ν.support fun ω hω => (h ω hω).const_mul (ν.mass_nonneg ω)

/-- A bound may fail on a rare event, if a crude bound `K` holds there. -/
theorem of_rare {bad : α → Prop} {K δ : ℝ} (h : μ.MeanLE g B) (rare : μ.pr bad ≤ δ) (nonneg : 0 ≤ K)
    (le : ∀ᵐ a ∂μ.toMeasure, |f a| ≤ K ∧ (¬bad a → |f a| ≤ g a)) (hbad : Measurable bad := by fun_prop)
    (hf : Measurable f := by fun_prop) : μ.MeanLE f (B + K * δ) := by
  classical
  refine (h.abs.add ((indicator rare hbad).const_mul nonneg)).of_le (le.mono fun a ⟨crude, fine⟩ => ?_) hf
  split_ifs with happens
  · linarith [abs_nonneg (g a)]
  · linarith [le_abs_self (g a), fine happens]

/-- The mean of `|f|` is at most the root of its mean square, since `2 B |f| ≤ f² + B²`. -/
theorem of_sq (h : μ.MeanLE (fun a => f a ^ 2) (B ^ 2)) (pos : 0 < B) (hf : Measurable f := by fun_prop) :
    μ.MeanLE f B := by
  refine (((h.add (const (sq_nonneg B))).const_mul (c := (2 * B)⁻¹) (by positivity)).of_le
    (ae_of_all _ fun a => ?_) hf).mono (le_of_eq (by field_simp; ring))
  rw [le_inv_mul_iff₀ (by positivity)]
  linarith [sq_nonneg (|f a| - B), sq_abs (f a)]

/-! ## Rules that follow the shape of the experiment -/

theorem map_iff {φ : α → β} {f : β → ℝ} (hφ : Measurable φ := by fun_prop) (hf : Measurable f := by fun_prop) :
    (μ.map φ).MeanLE f B ↔ μ.MeanLE (fun a => f (φ a)) B := by
  have integrable := integrable_map_measure (μ := μ) hf.aestronglyMeasurable hφ.aemeasurable
  rw [← μ.toMeasure_map hφ] at integrable
  exact ⟨fun h => ⟨hf.fun_comp hφ, integrable.1 h.integrable, (μ.ex_map hφ hf.abs).ge.trans h.le⟩,
    fun h => ⟨hf, integrable.2 h.integrable, (μ.ex_map hφ hf.abs).trans_le h.le⟩⟩

protected theorem map {φ : α → β} {f : β → ℝ} (h : μ.MeanLE (fun a => f (φ a)) B) (hφ : Measurable φ := by fun_prop)
    (hf : Measurable f := by fun_prop) : (μ.map φ).MeanLE f B := (map_iff hφ hf).2 h

/-- Bound the mean for each value of the first draw, and then average the bound. -/
protected theorem bind {K : α → Random β} {f : β → ℝ} (average : μ.MeanLE g B)
    (each : ∀ᵐ a ∂μ.toMeasure, (K a).MeanLE f (g a)) (hK : Measurable K := by fun_prop)
    (hf : Measurable f := by fun_prop) : (μ.bind K).MeanLE f B := by
  have means : μ.MeanLE (fun a => (K a).ex fun b => |f b|) B :=
    average.of_le (each.mono fun a h => (abs_of_nonneg ((K a).ex_nonneg fun _ => abs_nonneg _)).trans_le h.le)
  have integrable : Integrable f (μ.bind K).toMeasure := by
    rw [μ.toMeasure_bind hK]
    exact (Measure.integrable_comp_iff (κ := kernel hK) hf.aestronglyMeasurable).2
      ⟨each.mono fun _ h => h.integrable, means.integrable⟩
  exact ⟨hf, integrable, (μ.ex_bind integrable.abs).trans_le (le_of_abs_le means.abs_ex_le)⟩

/-- The same, for a bound that does not depend on the first draw. -/
theorem bind_const {K : α → Random β} {f : β → ℝ} (each : ∀ᵐ a ∂μ.toMeasure, (K a).MeanLE f B)
    (hK : Measurable K := by fun_prop) (hf : Measurable f := by fun_prop) : (μ.bind K).MeanLE f B :=
  .bind (g := fun _ => B) (of_bounded (each.mono fun _ h => (abs_of_nonneg h.nonneg).le)) each hK hf

/-- For two independent samples, we may fix the second and average over the first. -/
theorem prod_symm {ν : Random β} {f : β × α → ℝ} (average : μ.MeanLE g B)
    (each : ∀ᵐ a ∂μ.toMeasure, ν.MeanLE (fun b => f (b, a)) (g a)) (hf : Measurable f := by fun_prop) :
    (ν.prod μ).MeanLE f B :=
  ν.prod_eq_symm μ ▸ average.bind (each.mono fun _ h => h.map)

variable [Fintype ι] {ν : ι → Random α}

theorem pi_apply (i : ι) (h : (ν i).MeanLE f B) : (pi ν).MeanLE (fun x => f (x i)) B :=
  (map_iff (measurable_pi_apply i) h.measurable).1 ((pi_map_apply ν i).symm ▸ h)

/-- The bounds for independent factors multiply. -/
theorem pi_prod {f : ι → α → ℝ} {B : ι → ℝ} (h : ∀ i, (ν i).MeanLE (f i) (B i)) :
    (pi ν).MeanLE (fun x => ∏ i, f i (x i)) (∏ i, B i) := by
  refine ⟨Finset.measurable_fun_prod _ fun i _ => (h i).measurable.fun_comp (measurable_pi_apply i),
    .fintype_prod fun i => (h i).integrable, ?_⟩
  simp only [abs_prod]
  exact (integral_fintype_prod_eq_prod fun i a => |f i a|).trans_le <|
    prod_le_prod₀ (fun i _ => (ν i).ex_nonneg fun _ => abs_nonneg _) fun i _ => (h i).le

end MeanLE

/-- Two means can be exchanged if the function has an integrable bound that depends on one variable only. -/
theorem ex_comm_of_le {ν : Random β} {f : α → β → ℝ} {g : β → ℝ} (integrable : Integrable g ν.toMeasure)
    (le : ∀ᵐ a ∂μ.toMeasure, ∀ b, |f a b| ≤ g b) (hf : Measurable fun p : α × β => f p.1 p.2 := by fun_prop) :
    (μ.ex fun a => ν.ex (f a)) = ν.ex fun b => μ.ex (f · b) := by
  refine integral_integral_swap ((integrable.comp_snd μ.toMeasure).mono' hf.aestronglyMeasurable ?_)
  exact (Measure.quasiMeasurePreserving_fst.ae le).mono fun p le => le p.2

end PlantedClique.Random
