import ConcreteGap.Cut.Gaussian.Holder
import ConcreteGap.Cut.Gaussian.Monotone
import Shared.Probability.Concentration.SubGaussian

/-!
# Concentration of monotone colorings

Let each vertex have a color that is a monotone function of a Gaussian vector, and suppose that every upward shift `u` is
outdone at each vertex `v` by a shift `h v`, where the `h v` together are only `√Λ` times as long as `u`. Then the Hölder
inequality separates the vertices, and Hoeffding's lemma bounds each of them.
-/

noncomputable section
namespace ConcreteGap.Gaussian
open MeasureTheory Real Matrix

variable {ι V C : Type} [Fintype ι] [Fintype V] [Finite C] [MeasurableSpace C] [MeasurableSingletonClass C]

/-- `μ` is the law of `X`, as a function of a standard Gaussian vector. -/
def IsLawOf {C : Type} (X : (ι → ℝ) → C) (μ : Law C) : Prop := ∀ f : C → ℝ, μ.ex f = ∫ z, f (X z) ∂stdGaussian ι

theorem exists_isLawOf {X : (ι → ℝ) → C} (mX : Measurable X) : ∃ μ, IsLawOf X μ := by
  let _ := Fintype.ofFinite C
  have sum (f : C → ℝ) : ∑ c, ((stdGaussian ι).map X).real {c} * f c = ∫ z, f (X z) ∂stdGaussian ι :=
    (integral_fintype .of_finite).symm.trans (integral_map mX.aemeasurable .of_discrete)
  exact ⟨.ofMass (fun c => ((stdGaussian ι).map X).real {c}) (fun _ => measureReal_nonneg) (by simpa using sum fun _ => 1), sum⟩

theorem IsLawOf.pr_eq {X : (ι → ℝ) → C} {μ : Law C} (law : IsLawOf X μ) (mX : Measurable X) (E : C → Prop) :
    μ.pr E = (stdGaussian ι).real {z | E (X z)} := by
  classical
  exact (law _).trans (integral_ite_one ((measurable_of_finite E).comp mX).setOf)

variable [Preorder C] {Λ : ℝ} {X : (ι → ℝ) → V → C}

/-- The colors are monotone, and every upward shift is outdone at each vertex by a shift of its own. -/
structure HasShortShifts (Λ : ℝ) (X : (ι → ℝ) → V → C) : Prop where
  monotone : Monotone X
  shifts : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → ∃ h : V → ι → ℝ, ∑ v, h v ⬝ᵥ h v ≤ Λ * (u ⬝ᵥ u) ∧
    ∀ v z (s : ℝ), 0 ≤ s → X (z + s • u) v ≤ X (z + s • h v) v

omit [Finite C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- Increasing functions gain only from the positive part of a shift, and decreasing ones only from the negative part. -/
theorem HasShortShifts.matched (short : HasShortShifts Λ X) {G : V ⊕ V → C → ℝ} (up : ∀ v, Monotone (G (.inl v)))
    (down : ∀ v, Antitone (G (.inr v))) : ShiftsMatched Λ 0 fun k z => G k (X z (k.elim id id)) := fun u => by
  obtain ⟨h, price, gain⟩ := short.shifts (fun i => max (u i) 0) fun _ => le_max_right _ _
  obtain ⟨h', price', gain'⟩ := short.shifts (fun i => max (-u i) 0) fun _ => le_max_right _ _
  refine ⟨Sum.elim h fun v => -h' v, fun _ => 0, ?_, ?_⟩
  · have parts : (fun i => max (u i) 0) ⬝ᵥ (fun i => max (u i) 0) + (fun i => max (-u i) 0) ⬝ᵥ (fun i => max (-u i) 0) = u ⬝ᵥ u :=
      Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun i _ => by rcases le_total 0 (u i) with e | e <;> simp [e])
    simp only [add_zero, ← Finset.sum_div, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_dotProduct,
      dotProduct_neg, neg_neg]
    rw [← parts]
    linarith
  · rintro (v | v) z s hs <;> rw [mul_zero, add_zero]
    · refine up v (le_trans (short.monotone (fun i => ?_) v) (gain v z s hs))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left (u i) 0) hs)
    · have := gain' v (z + s • -h' v - s • fun i => max (-u i) 0) s hs
      rw [sub_add_cancel] at this
      refine down v (this.trans (short.monotone (fun i => ?_) v))
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (le_max_left (-u i) 0) hs]

/-- **Hoeffding's bound, with `Λ` times the variance.** -/
theorem HasShortShifts.concentrated (short : HasShortShifts Λ X) (hΛ : 0 < Λ) (mX : Measurable X) {μ : Law (V → C)}
    (law : IsLawOf X μ) (F F' : V → C → ℝ) (l l' : V → ℝ) (mono : ∀ v, Monotone (F v)) (mono' : ∀ v, Monotone (F' v))
    (range : ∀ v a b, F v a - F v b ≤ l v) (range' : ∀ v a b, F' v a - F' v b ≤ l' v) :
    μ.ex (fun x => exp (∑ v, (F v (x v) - F' v (x v)) - μ.ex fun x => ∑ v, (F v (x v) - F' v (x v)))) ≤
      exp (Λ / 8 * ∑ v, (l v ^ 2 + l' v ^ 2)) := by
  let G : V ⊕ V → C → ℝ := Sum.elim F fun v a => -F' v a
  let term (k : V ⊕ V) (x : V → C) : ℝ := G k (x (k.elim id id))
  have total (x : V → C) : ∑ v, (F v (x v) - F' v (x v)) = ∑ k, term k x := by
    simp [term, G, Fintype.sum_sum_type, sub_eq_add_neg, Finset.sum_add_distrib]
  have bounded (f : (V → C) → ℝ) : ∃ B, Bounded B fun z => f (X z) :=
    (Set.finite_range fun x => |f x|).bddAbove.imp fun B bound => ⟨(measurable_of_finite f).comp mX, fun z => bound ⟨_, rfl⟩⟩
  choose B bounded using bounded
  have continuous {f : C → ℝ} (mono : Monotone f) (v : V) :=
    ae_continuousAt_of_monotone (F := fun z => f (X z v)) fun _ _ le => mono (short.monotone le v)
  have holder := (short.matched (G := fun k a => Λ * G k a) (fun v _ _ le => mul_le_mul_of_nonneg_left (mono v le) hΛ.le)
    fun v _ _ le => mul_le_mul_of_nonneg_left (neg_le_neg (mono' v le)) hΛ.le).holder (F := fun k z => Λ * term k (X z))
    (fun k => bounded fun x => Λ * term k x) hΛ (by
      rintro (v | v)
      · exact (continuous (mono v) v).mono fun z hz => continuousAt_const.mul hz
      · exact (continuous (mono' v) v).mono fun z hz => continuousAt_const.mul hz.neg)
  have hoeffding (k : V ⊕ V) :
      log (∫ z, exp (Λ * term k (X z)) ∂stdGaussian ι) ≤ Λ * (μ.ex (term k) + Λ / 8 * Sum.elim l l' k ^ 2) := by
    have bound := Law.subGaussian_of_sub_le (μ := μ) (X := term k) (c := Sum.elim l l' k) (fun a _ b _ => by
      rcases k with v | v
      exacts [range v _ _, (neg_sub_neg _ _).trans_le (range' v _ _)]) Λ
    simp only [mul_sub, exp_sub, law fun a => exp _ / _, integral_div, div_le_iff₀ (exp_pos _), ← exp_add] at bound
    rw [log_le_iff_le_exp ((exp_pos _).trans_le ((bounded fun x => Λ * term k x).integral_scale_mem exp).1)]
    exact bound.trans_eq (congrArg exp (by ring))
  have sum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hoeffding k
  rw [← Finset.mul_sum, ← inv_mul_le_iff₀ hΛ, Finset.sum_add_distrib, ← Finset.mul_sum,
    Fintype.sum_sum_type fun k => Sum.elim l l' k ^ 2] at sum
  simp only [← Finset.mul_sum, inv_mul_cancel_left₀ hΛ.ne'] at holder
  simp only [total, Law.ex_sum, exp_sub]
  rw [law, integral_div, div_le_iff₀ (exp_pos _), ← exp_add, Finset.sum_add_distrib]
  exact holder.trans (exp_le_exp.2 (by rw [add_zero]; exact sum.trans_eq (add_comm _ _)))

end ConcreteGap.Gaussian
