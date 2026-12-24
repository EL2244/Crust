import ConcreteGap.Cut.Gaussian.Isoperimetry

/-!
# Trading a block of Gaussians for one

An event depends on Gaussians that are divided into blocks. Given the other blocks, one block makes the event happen with some
probability. Replace the block by a single Gaussian `z`, and let the event happen when `z` lies in the upper tail of that
probability. This is Ehrhard's symmetrization. When all blocks have been replaced, the event has the same probability as
before and is monotone. By the isoperimetric inequality, shifts that kept the old event true also keep the new one true.
-/

noncomputable section
namespace ConcreteGap.Gaussian
open MeasureTheory Matrix

variable {ι B : Type} [Fintype ι] [DecidableEq B] (block : ι → B) {ψ φ : (ι → ℝ) → Prop}

/-- `x` with the block `b` taken from `y`. -/
def resample (b : B) (x y : ι → ℝ) : ι → ℝ := fun i => if block i = b then y i else x i

/-- The event after the blocks in a list have been replaced by coordinates of `z`. -/
def symmetrizeAlong (ψ : (ι → ℝ) → Prop) : List B → (B → ℝ) → (ι → ℝ) → Prop
  | [], _, x => ψ x
  | b :: l, z, x => normalCDF (-z b) ≤ (stdGaussian ι).real {y | symmetrizeAlong ψ l z (resample block b x y)}

/-- The event after all blocks have been replaced. -/
def symmetrize [Fintype B] (ψ : (ι → ℝ) → Prop) (z : B → ℝ) : Prop := symmetrizeAlong block ψ Finset.univ.toList z 0

section Sections
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {P : α → β → Prop}

theorem bounded_section (ν : Measure β) [IsProbabilityMeasure ν] (mP : Measurable fun p : α × β => P p.1 p.2) :
    Bounded 1 fun a => ν.real {b | P a b} :=
  ⟨(measurable_measure_prodMk_left mP.setOf).ennreal_toReal,
    fun _ => (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one⟩

theorem integral_section_swap (mP : Measurable fun p : α × β => P p.1 p.2) :
    ∫ a, ν.real {b | P a b} ∂μ = ∫ b, μ.real {a | P a b} ∂ν := by
  refine (measureReal_prod mP.setOf).symm.trans ?_
  rw [← Measure.prod_swap, map_measureReal_apply measurable_swap mP.setOf]
  exact measureReal_prod (measurable_swap mP.setOf)

omit [Fintype ι] in
@[fun_prop] theorem measurable_resample (b : B) {x y : α → ι → ℝ} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => resample block b (x a) (y a) :=
  Measurable.of_eval fun i => by unfold resample; split_ifs; exacts [hy.eval, hx.eval]

theorem measurable_symmetrizeAlong (mψ : Measurable ψ) (l : List B) (z : α → B → ℝ) (x : α → ι → ℝ)
    (hz : Measurable z := by fun_prop) (hx : Measurable x := by fun_prop) :
    Measurable fun a => symmetrizeAlong block ψ l (z a) (x a) := by
  induction l generalizing α with
  | nil => exact mψ.comp hx
  | cons b l ih =>
    refine Measurable.le' (by fun_prop) ?_
    exact (bounded_section (P := fun a y => symmetrizeAlong block ψ l (z a) (resample block b (x a) y)) _
      (ih (fun p : α × (ι → ℝ) => z p.1) (fun p => resample block b (x p.1) p.2) (by fun_prop) (by fun_prop))).measurable

end Sections

theorem measure_comp {κ : Type} [Fintype κ] (mψ : Measurable ψ) {e : ι → κ} (injective : Function.Injective e) :
    (stdGaussian κ).real {x | ψ fun i => x (e i)} = (stdGaussian ι).real {x | ψ x} := by
  rw [← stdGaussian_map_comp injective, map_measureReal_apply (by fun_prop) mψ.setOf]; rfl

/-- Drawing a block afresh does not change the probability. -/
theorem integral_resample (mψ : Measurable ψ) (b : B) :
    ∫ x, (stdGaussian ι).real {y | ψ (resample block b x y)} ∂stdGaussian ι = (stdGaussian ι).real {x | ψ x} := by
  rw [← measure_comp mψ (e := fun i => if block i = b then Sum.inr i else Sum.inl i)
    (fun i j e => by dsimp only at e; split_ifs at e <;> simp_all), measure_sumElim (by fun_prop)]
  simp only [apply_ite (Sum.elim _ _), Sum.elim_inl, Sum.elim_inr]; rfl

/-- `Φ (-z)` is uniform between zero and one. -/
theorem measure_normalCDF_le {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) : stdNormal.real {z | normalCDF (-z) ≤ p} = p := by
  rcases p0.eq_or_lt with rfl | p0
  · simp [(normalCDF_pos _).not_ge]
  rcases p1.eq_or_lt with rfl | p1
  · simp [normalCDF_le_one]
  obtain ⟨a, rfl⟩ := mem_range_of_exists_le_of_exists_ge continuous_normalCDF
    (tendsto_normalCDF_atBot.eventually_le_const p0).exists (tendsto_normalCDF_atTop.eventually_const_le p1).exists
  simp only [normalCDF_strictMono.le_iff_le, neg_le (b := a)]
  exact (stdNormal_real_Ici (-a)).trans (by rw [normalCDF_neg, sub_sub_cancel])

theorem symmetrizeAlong_update {b : B} {l : List B} (new : b ∉ l) (z : B → ℝ) (t : ℝ) :
    symmetrizeAlong block ψ l (Function.update z b t) = symmetrizeAlong block ψ l z := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.mem_cons, not_or] at new
    funext x
    simp only [symmetrizeAlong, ih new.2, Function.update_of_ne (Ne.symm new.1)]

variable [Fintype B]

theorem measurable_symmetrize (mψ : Measurable ψ) : Measurable (symmetrize block ψ) :=
  measurable_symmetrizeAlong block mψ _ (fun z => z) fun _ => 0

/-- A larger event has a larger symmetrization. -/
theorem symmetrize_mono (h : ∀ x, ψ x → φ x) {z : B → ℝ} : symmetrize block ψ z → symmetrize block φ z := by
  suffices ∀ l x, symmetrizeAlong block ψ l z x → symmetrizeAlong block φ l z x from this _ 0
  intro l
  induction l with
  | nil => exact h
  | cons b l ih => exact fun x large => le_trans large (measureReal_mono fun y => ih _)

/-- When all blocks have been replaced, the old variables no longer matter. -/
theorem symmetrizeAlong_univ (z : B → ℝ) (x : ι → ℝ) : symmetrizeAlong block ψ Finset.univ.toList z x ↔ symmetrize block ψ z := by
  suffices ∀ l x x', (∀ i, block i ∉ l → x i = x' i) → symmetrizeAlong block ψ l z x = symmetrizeAlong block ψ l z x' from
    (this _ x 0 (by simp)).to_iff
  intro l
  induction l with
  | nil => exact fun x x' same => congrArg ψ (funext fun i => same i (by simp))
  | cons b l ih =>
    intro x x' same
    have (y : ι → ℝ) := ih (resample block b x y) (resample block b x' y) fun i old => by
      unfold resample; split_ifs with e; exacts [rfl, same i (by simp [e, old])]
    simp only [symmetrizeAlong, this]

/-- **Symmetrization keeps the probability.** -/
theorem measure_symmetrize (mψ : Measurable ψ) :
    (stdGaussian B).real {z | symmetrize block ψ z} = (stdGaussian ι).real {x | ψ x} := by
  classical
  suffices along : ∀ l : List B, l.Nodup →
      ∫ z, (stdGaussian ι).real {x | symmetrizeAlong block ψ l z x} ∂stdGaussian B = (stdGaussian ι).real {x | ψ x} by
    rw [← along _ Finset.univ.nodup_toList, ← integral_ite_one (measurable_symmetrize block mψ).setOf]
    exact integral_congr fun z => by by_cases h : symmetrize block ψ z <;> simp [symmetrizeAlong_univ, h]
  intro l nodup
  induction l with
  | nil => simp [symmetrizeAlong]
  | cons b l ih =>
    obtain ⟨new, nodup⟩ := List.nodup_cons.1 nodup
    have bounded := bounded_section (P := symmetrizeAlong block ψ (b :: l)) (stdGaussian ι)
      (measurable_symmetrizeAlong block mψ _ Prod.fst Prod.snd)
    rw [← ih nodup]
    refine (integral_pi_update b bounded.measurable bounded.integrable).trans (integral_congr fun z => ?_)
    simp only [symmetrizeAlong, symmetrizeAlong_update block new, Function.update_self]
    have chance := bounded_section (P := fun x y => symmetrizeAlong block ψ l z (resample block b x y)) (stdGaussian ι)
      (measurable_symmetrizeAlong block mψ l (fun _ => z) fun p : (ι → ℝ) × (ι → ℝ) => resample block b p.1 p.2)
    have tail : Measurable fun p : ℝ × (ι → ℝ) => normalCDF (-p.1) := by fun_prop
    refine (integral_section_swap (tail.le' (chance.measurable.comp measurable_snd))).trans ?_
    simp only [measure_normalCDF_le measureReal_nonneg measureReal_le_one]
    exact integral_resample block (measurable_symmetrizeAlong block mψ l (fun _ => z) fun x => x) b

/-- The length of the part of `h` in each block. -/
def blockNorms (h : ι → ℝ) (b : B) : ℝ := l2Norm (resample block b 0 h)

theorem blockNorms_dot_self (h : ι → ℝ) : blockNorms block h ⬝ᵥ blockNorms block h = h ⬝ᵥ h := by
  simp only [dotProduct, blockNorms, ← sq, l2Norm_sq_real]
  rw [Finset.sum_comm]
  simp [resample]

omit [Fintype B] in
theorem blockNorms_smul {s : ℝ} (hs : 0 ≤ s) (h : ι → ℝ) : blockNorms block (s • h) = s • blockNorms block h := by
  funext b
  rw [blockNorms, show resample block b 0 (s • h) = s • resample block b 0 h by funext i; simp [resample], l2Norm_real_smul,
    abs_of_nonneg hs]
  rfl

/-- **Shifts pass through symmetrization.** If adding `h` makes up for any change of each variable by the entry of `u` for its
block, then adding the lengths of the blocks of `h` makes up for subtracting `u`. -/
theorem symmetrize_shift (mψ : Measurable ψ) {u z z' : B → ℝ} {h : ι → ℝ} (u0 : ∀ b, 0 ≤ u b)
    (makesUp : ∀ x x' : ι → ℝ, (∀ i, |x' i - x i - h i| ≤ u (block i)) → ψ x → ψ x')
    (moved : ∀ b, z b - u b + blockNorms block h b ≤ z' b) : symmetrize block ψ z → symmetrize block ψ z' := by
  suffices ∀ (l : List B) (x x' : ι → ℝ), (∀ i, block i ∉ l → |x' i - x i - h i| ≤ u (block i)) →
      symmetrizeAlong block ψ l z x → symmetrizeAlong block ψ l z' x' from this _ 0 0 (by simp)
  intro l
  induction l with
  | nil => exact fun x x' near => makesUp x x' fun i => near i (by simp)
  | cons b l ih =>
    intro x x' near large
    let part := resample block b 0 h
    have enlarged := isoperimetry (D' := {y | symmetrizeAlong block ψ l z' (resample block b x' (part + y))}) (u0 b)
      (fun y hy y' short => ih (resample block b x y) _ (fun i old => by
        by_cases e : block i = b
        · refine le_trans (le_of_eq (congrArg _ ?_)) (e ▸ (abs_apply_le_l2Norm (y' - y) i).trans short)
          simp only [part, resample, ite_eq_left e, Pi.add_apply, Pi.sub_apply]; ring
        · simpa only [resample, ite_eq_right e] using near i (by simp [e, old])) hy) large
    have back := le_measure_translate (h := -part) (r := blockNorms block h b)
      (measurable_symmetrizeAlong block mψ l (fun _ => z') fun y : ι → ℝ => resample block b x' (part + y)) (l2Norm_nonneg _)
      (by rw [dotProduct_self_eq_l2Norm_sq, l2Norm_neg]; rfl) enlarged
    simp only [add_neg_cancel_left] at back
    exact (normalCDF_mono (by linarith [moved b])).trans back

/-- The symmetrized event is monotone, whether or not the old one was. -/
theorem monotone_symmetrize (mψ : Measurable ψ) {z z' : B → ℝ} (le : z ≤ z') : symmetrize block ψ z → symmetrize block ψ z' := by
  refine symmetrize_shift block mψ (u := 0) (h := (0 : ℝ) • 0) (fun _ => le_rfl) (fun x x' near => ?_) fun b => ?_
  · rw [show x' = x from funext fun i => by simpa [sub_eq_zero] using near i]; exact id
  · rw [blockNorms_smul block le_rfl]; simpa using le b

end ConcreteGap.Gaussian
