import ConcreteGap.Cut.Transfer.Symmetrization

/-!
# What else symmetrization keeps

The result does not depend on the names of the variables within a block. Events that differ rarely still differ rarely
afterwards. And an event that is reversed by negating the variables stays so.
-/

noncomputable section
namespace ConcreteGap.Gaussian
open MeasureTheory Matrix

variable {ι κ I B : Type} [Fintype ι] [Fintype κ] [Fintype B] [DecidableEq B] {ψ : (ι → ℝ) → Prop}

/-! ## Renaming the variables -/

/-- Variables that the event does not read can be left out. -/
theorem symmetrize_comp (block : κ → B) (mψ : Measurable ψ) {e : ι → κ} (injective : Function.Injective e) :
    symmetrize block (fun x => ψ fun i => x (e i)) = symmetrize (fun i => block (e i)) ψ := by
  funext z
  suffices ∀ l x, symmetrizeAlong block (fun x => ψ fun i => x (e i)) l z x =
      symmetrizeAlong (fun i => block (e i)) ψ l z fun i => x (e i) from this _ 0
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons b l ih =>
    intro x
    simp only [symmetrizeAlong, ih]
    exact congrArg (_ ≤ ·) (measure_comp (measurable_symmetrizeAlong (fun i => block (e i)) mψ l (fun _ => z)
      fun y : ι → ℝ => resample (fun i => block (e i)) b (fun i => x (e i)) y) injective)

section
variable {ψ' : (κ → ℝ) → Prop} {name : ι → I} {name' : κ → I} (mψ : Measurable ψ) (mψ' : Measurable ψ')
  (injective : Function.Injective name) (injective' : Function.Injective name')
  (same : ∀ x : I → ℝ, (ψ fun i => x (name i)) ↔ ψ' fun k => x (name' k))
include mψ mψ' injective injective' same

/-- Two descriptions of one event, by different finite sets of the variables `I`, have the same symmetrization. -/
theorem symmetrize_congr (block : I → B) :
    symmetrize (fun i => block (name i)) ψ = symmetrize (fun k => block (name' k)) ψ' := by
  classical
  let S : Finset I := Finset.univ.image name ∪ Finset.univ.image name'
  have mem (i : ι) : name i ∈ S := by simp [S]
  have mem' (k : κ) : name' k ∈ S := by simp [S]
  refine (symmetrize_comp (fun s : S => block s) mψ (e := fun i => ⟨name i, mem i⟩)
    fun _ _ e => injective (congrArg Subtype.val e)).symm.trans (.trans (congrArg _ (funext fun x => propext ?_))
    (symmetrize_comp (fun s : S => block s) mψ' (e := fun k => ⟨name' k, mem' k⟩)
      fun _ _ e => injective' (congrArg Subtype.val e)))
  simpa only [mem, mem', dite_true] using same fun s => if h : s ∈ S then x ⟨s, h⟩ else 0

theorem measure_congr_names : (stdGaussian ι).real {x | ψ x} = (stdGaussian κ).real {x | ψ' x} := by
  rw [← measure_symmetrize (fun _ => ()) mψ, ← measure_symmetrize (fun _ => ()) mψ',
    symmetrize_congr mψ mψ' injective injective' same fun _ => ()]

end

/-! ## Disagreement -/

theorem measure_and_not {φ : (ι → ℝ) → Prop} (mφ : Measurable φ) (le : ∀ x, φ x → ψ x) :
    (stdGaussian ι).real {x | ψ x ∧ ¬φ x} = (stdGaussian ι).real {x | ψ x} - (stdGaussian ι).real {x | φ x} :=
  measureReal_sdiff (s₁ := {x | ψ x}) (s₂ := {x | φ x}) le mφ.setOf

/-- **Symmetrized events disagree no more often,** because all of them lie between their intersection and their union. -/
theorem measure_disagree_le {K : Type} [Countable K] [Nonempty K] (block : ι → B) {ψ : K → (ι → ℝ) → Prop}
    (mψ : ∀ k, Measurable (ψ k)) :
    (stdGaussian B).real {z | ∃ k l, ¬(symmetrize block (ψ k) z ↔ symmetrize block (ψ l) z)} ≤
      (stdGaussian ι).real {x | ∃ k l, ¬(ψ k x ↔ ψ l x)} := by
  have le (x : ι → ℝ) (all : ∀ k, ψ k x) : ∃ k, ψ k x := ⟨Classical.arbitrary K, all _⟩
  calc _ ≤ (stdGaussian B).real {z | symmetrize block (fun x => ∃ k, ψ k x) z ∧ ¬symmetrize block (fun x => ∀ k, ψ k x) z} := by
        refine measureReal_mono fun z ⟨k, l, differ⟩ => ?_
        have upper (k : K) := symmetrize_mono block (ψ := ψ k) (φ := fun x => ∃ k, ψ k x) (z := z) fun _ h => ⟨k, h⟩
        have lower (k : K) := symmetrize_mono block (ψ := fun x => ∀ k, ψ k x) (φ := ψ k) (z := z) fun _ h => h k
        exact ⟨by_contra fun h => differ (iff_of_false (mt (upper k) h) (mt (upper l) h)),
          fun h => differ (iff_of_true (lower k h) (lower l h))⟩
    _ = (stdGaussian ι).real {x | (∃ k, ψ k x) ∧ ¬∀ k, ψ k x} := by
        rw [measure_and_not (measurable_symmetrize block (.forall mψ)) fun _ => symmetrize_mono block le,
          measure_and_not (.forall mψ) le, measure_symmetrize block (.exists mψ), measure_symmetrize block (.forall mψ)]
    _ ≤ _ := by
        refine measureReal_mono fun x ⟨⟨k, hk⟩, notAll⟩ => ?_
        obtain ⟨l, hl⟩ := not_forall.1 notAll
        exact ⟨k, l, fun e => hl (e.1 hk)⟩

/-- The same for two events. -/
theorem measure_differ_le {φ : (ι → ℝ) → Prop} (block : ι → B) (mψ : Measurable ψ) (mφ : Measurable φ) :
    (stdGaussian B).real {z | ¬(symmetrize block ψ z ↔ symmetrize block φ z)} ≤ (stdGaussian ι).real {x | ¬(ψ x ↔ φ x)} := by
  have pair := measure_disagree_le block (ψ := fun b : Bool => cond b ψ φ) (Bool.rec mφ mψ)
  refine (measureReal_mono fun z h => ?_).trans (pair.trans (measureReal_mono ?_))
  · exact ⟨true, false, h⟩
  · rintro x ⟨_ | _, _ | _, differ⟩ same
    exacts [differ .rfl, differ same.symm, differ same, differ .rfl]

/-! ## Fair events -/

/-- Of `x` and `-x` at least one lies in the event, and almost always only one. -/
structure IsFair (ψ : (ι → ℝ) → Prop) : Prop where
  measurable : Measurable ψ
  either : ∀ x, ψ x ∨ ψ (-x)
  not_both : ∀ᵐ x ∂stdGaussian ι, ¬(ψ x ∧ ψ (-x))

theorem stdGaussian_map_neg : (stdGaussian ι).map (fun x => -x) = stdGaussian ι := by
  classical
  simpa [neg_mulVec] using stdGaussian_map_mulVec (A := (-1 : Matrix ι ι ℝ)) (by simp)

theorem measure_both (mψ : Measurable ψ) (either : ∀ x, ψ x ∨ ψ (-x)) :
    (stdGaussian ι).real {x | ψ x ∧ ψ (-x)} = 2 * (stdGaussian ι).real {x | ψ x} - 1 := by
  have reversed : (stdGaussian ι).real {x | ¬ψ (-x)} = 1 - (stdGaussian ι).real {x | ψ x} := by
    rw [← probReal_compl_eq_one_sub mψ.setOf]
    conv_rhs => rw [← stdGaussian_map_neg]
    exact (map_measureReal_apply (f := fun x : ι → ℝ => -x) (by fun_prop) mψ.setOf.compl).symm
  have := measure_and_not (ψ := ψ) (φ := fun x => ¬ψ (-x)) (by fun_prop) fun x => (either x).resolve_right
  simp only [not_not] at this
  linarith

theorem IsFair.half (fair : IsFair ψ) : (stdGaussian ι).real {x | ψ x} = 1 / 2 := by
  have null : (stdGaussian ι).real {x | ψ x ∧ ψ (-x)} = 0 := (measureReal_eq_zero_iff).2 (compl_mem_ae_iff.1 fair.not_both)
  linarith [measure_both fair.measurable fair.either]

theorem isFair_of_half (mψ : Measurable ψ) (either : ∀ x, ψ x ∨ ψ (-x)) (half : (stdGaussian ι).real {x | ψ x} = 1 / 2) :
    IsFair ψ :=
  have null : (stdGaussian ι).real {x | ψ x ∧ ψ (-x)} = 0 := by linarith [measure_both mψ either]
  ⟨mψ, either, compl_mem_ae_iff.2 ((measureReal_eq_zero_iff).1 null)⟩

/-- **Symmetrization keeps an event fair.** -/
theorem IsFair.symmetrize (fair : IsFair ψ) (block : ι → B) : IsFair (symmetrize block ψ) := by
  refine isFair_of_half (measurable_symmetrize block fair.measurable) (fun z => ?_)
    ((measure_symmetrize block fair.measurable).trans fair.half)
  suffices ∀ l x, symmetrizeAlong block ψ l z x ∨ symmetrizeAlong block ψ l (-z) (-x) by
    simpa only [Gaussian.symmetrize, neg_zero] using this Finset.univ.toList 0
  intro l
  induction l with
  | nil => exact fair.either
  | cons b l ih =>
    intro x
    have negate (y : ι → ℝ) : -resample block b x y = resample block b (-x) (-y) := by
      funext i; simp only [Pi.neg_apply, resample]; split_ifs <;> rfl
    have other := map_measureReal_apply (μ := stdGaussian ι) (f := fun y => -y) (by fun_prop)
      (measurable_symmetrizeAlong block fair.measurable l (fun _ => -z) fun y : ι → ℝ => resample block b (-x) y).setOf
    rw [stdGaussian_map_neg] at other
    have total : 1 ≤ (stdGaussian ι).real {y | symmetrizeAlong block ψ l z (resample block b x y)} +
        (stdGaussian ι).real {y | symmetrizeAlong block ψ l (-z) (resample block b (-x) y)} := by
      rw [other, ← probReal_univ (μ := stdGaussian ι)]
      refine le_trans (measureReal_mono fun y _ => ?_) (measureReal_union_le _ _)
      have := ih (resample block b x y)
      rwa [negate] at this
    simp only [symmetrizeAlong, Pi.neg_apply, normalCDF_neg]
    by_contra! neither
    linarith [neither.1, neither.2]

/-- The sum of two different variables is a fair coin. -/
theorem isFair_add {i j : ι} (ne : i ≠ j) : IsFair fun x : ι → ℝ => 0 ≤ x i + x j := by
  classical
  refine isFair_of_half (by fun_prop) (fun x => (le_total 0 (x i + x j)).imp_right fun h => ?_) ?_
  · simp only [Pi.neg_apply]; linarith
  · rw [← normalCDF_zero, ← measure_halfSpace (h := -(Pi.single i 1 + Pi.single j 1 : ι → ℝ)) (by simp [ne, ne.symm])]
    simp only [mul_zero, neg_dotProduct, add_dotProduct, single_dotProduct, one_mul, neg_nonpos]

end ConcreteGap.Gaussian
