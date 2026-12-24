import Shared.ComplexAnalysis.Derivative
import Shared.LinearAlgebra.MeanValue

/-! # Segments in the complex plane, and integrals along them -/

open Filter Topology Set MeasureTheory

variable {f g : ℂ → ℂ} {S : Set ℂ} {a b : ℂ}

theorem Convex.add_ofReal_mul_sub_mem (hS : Convex ℝ S) (ha : a ∈ S) (hb : b ∈ S) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : a + t * (b - a) ∈ S :=
  Complex.real_smul ▸ hS.add_smul_sub_mem ha hb ht

theorem Complex.convex_of_segment (h : ∀ a ∈ S, ∀ b ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ S) :
    Convex ℝ S := fun a ha b hb s t hs ht e => by
  obtain rfl : s = 1 - t := by linarith
  rw [show (1 - t) • a + t • b = a + t * (b - a) by simp only [Complex.real_smul]; push_cast; ring]
  exact h a ha b hb t ⟨ht, by linarith⟩

theorem Complex.norm_segment_sub_le (a b c : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖a + t * (b - a) - c‖ ≤ (1 - t) * ‖a - c‖ + t * ‖b - c‖ := by
  rw [show a + t * (b - a) - c = (1 - t : ℝ) * (a - c) + t * (b - c) by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (sub_nonneg.2 ht.2), Complex.norm_of_nonneg ht.1]

/-! ## Integrals over a real interval -/

/-- Every interval is parametrized by `[0, 1]`. -/
theorem intervalIntegral.mul_integral_comp_affine (f : ℝ → ℂ) (a b : ℝ) :
    (b - a) * ∫ s in 0..1, f (a + s * (b - a)) = ∫ x in a..b, f x := by
  have := smul_integral_comp_add_mul (a := 0) (b := 1) f (b - a) a
  rw [mul_zero, add_zero, mul_one, add_sub_cancel, Complex.real_smul, Complex.ofReal_sub] at this
  simpa only [mul_comm (b - a)] using this

/-- The integral of a jointly continuous function depends continuously on the parameter. -/
theorem ContinuousOn.parametric_intervalIntegral {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set X} {F : X × ℝ → E} {a b : ℝ} (hF : ContinuousOn F (S ×ˢ uIcc a b)) :
    ContinuousOn (fun t => ∫ x in a..b, F (t, x)) S := by
  have h : Continuous fun p : S × ℝ => F (p.1, projIcc (min a b) (max a b) min_le_max p.2) :=
    hF.comp_continuous (by fun_prop) fun p => ⟨p.1.2, Subtype.prop _⟩
  refine continuousOn_iff_continuous_domRestrict.2 ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (t : S) x => F (t, projIcc (min a b) (max a b) min_le_max x)) (μ := volume) h a b).congr fun t => ?_)
  exact intervalIntegral.integral_congr fun x hx => by simp only [projIcc_of_mem _ hx]

/-! ## Integrals along a segment -/

namespace segmentIntegral

theorem eq_curveIntegral (f : ℂ → ℂ) (a b : ℂ) :
    segmentIntegral f a b = ∫ᶜ z in Path.segment a b, ContinuousLinearMap.toSpanSingleton ℂ (f z) := by
  simp [segmentIntegral, curveIntegral_segment, AffineMap.lineMap_apply_module', add_comm a]

theorem continuousOn_comp (hS : Convex ℝ S) (hf : ContinuousOn f S) (ha : a ∈ S) (hb : b ∈ S) :
    ContinuousOn (fun s : ℝ => f (a + s * (b - a))) (uIcc 0 1) :=
  hf.comp' (by fun_prop) fun _ hs => hS.add_ofReal_mul_sub_mem ha hb (by rwa [uIcc_of_le zero_le_one] at hs)

@[simp] theorem same : segmentIntegral f a a = 0 := by simp [segmentIntegral]

theorem norm_le {C : ℝ} (h : ∀ s ∈ Icc (0 : ℝ) 1, ‖f (a + s * (b - a))‖ ≤ C) :
    ‖segmentIntegral f a b‖ ≤ C * ‖b - a‖ := by
  rw [segmentIntegral, norm_mul, mul_comm]
  gcongr
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) fun s hs =>
    h s (Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hs))

protected theorem sub (hS : Convex ℝ S) (hf : ContinuousOn f S) (hg : ContinuousOn g S) (ha : a ∈ S) (hb : b ∈ S) :
    segmentIntegral (fun z => f z - g z) a b = segmentIntegral f a b - segmentIntegral g a b := by
  simp only [segmentIntegral]
  rw [intervalIntegral.integral_sub (continuousOn_comp hS hf ha hb).intervalIntegrable
    (continuousOn_comp hS hg ha hb).intervalIntegrable, mul_sub]

protected theorem sum_mul {ι : Type*} (t : Finset ι) (k : ι → ℂ) {F : ι → ℂ → ℂ} (hS : Convex ℝ S)
    (hF : ∀ i ∈ t, ContinuousOn (F i) S) (ha : a ∈ S) (hb : b ∈ S) :
    segmentIntegral (fun z => ∑ i ∈ t, k i * F i z) a b = ∑ i ∈ t, k i * segmentIntegral (F i) a b := by
  simp only [segmentIntegral]
  rw [intervalIntegral.integral_finsetSum fun i hi =>
    (continuousOn_comp hS (hF i hi) ha hb).intervalIntegrable.const_mul (k i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [intervalIntegral.integral_const_mul, mul_left_comm]

/-- The fundamental theorem of calculus, with one-sided derivatives at the boundary of `S`. -/
theorem eq_sub_of_hasDerivWithinAt {F : ℂ → ℂ} (hS : Convex ℝ S) (hf : ContinuousOn f S)
    (hF : ∀ z ∈ S, HasDerivWithinAt F (f z) S z) (ha : a ∈ S) (hb : b ∈ S) : segmentIntegral f a b = F b - F a := by
  have line (s : ℝ) : HasDerivAt (fun s : ℝ => a + s * (b - a)) (b - a) s := by
    simpa using (((hasDerivAt_id' (s : ℂ)).mul_const (b - a)).const_add a).comp_ofReal
  have d (s) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s : ℝ => F (a + s * (b - a))) (f (a + s * (b - a)) * (b - a)) (Icc 0 1) s :=
    (hF _ (hS.add_ofReal_mul_sub_mem ha hb hs)).comp s (line s).hasDerivWithinAt fun _ => hS.add_ofReal_mul_sub_mem ha hb
  rw [segmentIntegral, mul_comm, ← intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (fun s hs => (d s hs).continuousWithinAt)
      (fun s hs => (d s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      ((continuousOn_comp hS hf ha hb).intervalIntegrable.mul_const _)]
  simp

/-- The fundamental theorem of calculus. -/
theorem eq_sub {F : ℂ → ℂ} (hS : Convex ℝ S) (hf : ContinuousOn f S) (hF : ∀ z ∈ S, HasDerivAt F (f z) z)
    (ha : a ∈ S) (hb : b ∈ S) : segmentIntegral f a b = F b - F a :=
  eq_sub_of_hasDerivWithinAt hS hf (fun z hz => (hF z hz).hasDerivWithinAt) ha hb

end segmentIntegral
