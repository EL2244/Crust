import Shared.ComplexAnalysis.Integral

/-! # Cauchy's theorem on a convex set

On a convex set a holomorphic function has a primitive, so its integral along a segment is additive. This remains true up
to the boundary, where the function need only be continuous. -/

open Filter Topology Set Metric

variable {f : ℂ → ℂ} {S : Set ℂ} {a b c : ℂ}

/-- **Cauchy's theorem** for a triangle. -/
theorem DifferentiableOn.segmentIntegral_add (hf : DifferentiableOn ℂ f S) (hS : Convex ℝ S) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) : segmentIntegral f a b + segmentIntegral f b c = segmentIntegral f a c := by
  obtain ⟨F, hF⟩ := hS.exists_forall_hasDerivWithinAt hf
  have e {x y} := segmentIntegral.eq_sub_of_hasDerivWithinAt (a := x) (b := y) hS hf.continuousOn hF
  rw [e ha hb, e hb hc, e ha hc, sub_add_sub_cancel']

/-- Cauchy's theorem up to the boundary: `f` need only be holomorphic on a convex set `U` into which `S` shrinks. -/
theorem DifferentiableOn.segmentIntegral_add_of_continuousOn {U : Set ℂ} {p : ℂ} (hf : DifferentiableOn ℂ f U)
    (hU : Convex ℝ U) (cont : ContinuousOn f S) (hS : Convex ℝ S) (hp : p ∈ S)
    (shrink : ∀ z ∈ S, ∀ t ∈ Ioo (0 : ℝ) 1, z + t * (p - z) ∈ U) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    segmentIntegral f a b + segmentIntegral f b c = segmentIntegral f a c := by
  have lim {x y} (hx : x ∈ S) (hy : y ∈ S) : Tendsto (fun t : ℝ => segmentIntegral f (x + t * (p - x)) (y + t * (p - y)))
      (𝓝[>] 0) (𝓝 (segmentIntegral f x y)) := by
    have joint : ContinuousOn (fun v : ℝ × ℝ => f (x + v.1 * (p - x) + v.2 * (y + v.1 * (p - y) - (x + v.1 * (p - x)))))
        (Icc 0 1 ×ˢ uIcc 0 1) :=
      cont.comp' (by fun_prop) fun v hv => hS.add_ofReal_mul_sub_mem (hS.add_ofReal_mul_sub_mem hx hp hv.1)
        (hS.add_ofReal_mul_sub_mem hy hp hv.1) (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hv.2)
    have h : ContinuousOn (fun t : ℝ => segmentIntegral f (x + t * (p - x)) (y + t * (p - y))) (Icc 0 1) :=
      ContinuousOn.fun_mul (by fun_prop) joint.parametric_intervalIntegral
    simpa using (h 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
  refine tendsto_nhds_unique_of_eventuallyEq ((lim ha hb).add (lim hb hc)) (lim ha hc) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
  exact hf.segmentIntegral_add hU (shrink a ha t ht) (shrink b hb t ht) (shrink c hc t ht)

/-- On a convex set, the integral from a fixed point is a primitive. -/
theorem DifferentiableOn.hasDerivAt_segmentIntegral (hf : DifferentiableOn ℂ f S) (hS : Convex ℝ S) (ha : a ∈ S)
    (hb : S ∈ 𝓝 b) : HasDerivAt (segmentIntegral f a) (f b) b := by
  obtain ⟨F, hF⟩ := hS.exists_forall_hasDerivWithinAt hf
  refine (((hF b (mem_of_mem_nhds hb)).hasDerivAt hb).sub_const (F a)).congr_of_eventuallyEq ?_
  filter_upwards [hb] with z hz using segmentIntegral.eq_sub_of_hasDerivWithinAt hS hf.continuousOn hF ha hz
