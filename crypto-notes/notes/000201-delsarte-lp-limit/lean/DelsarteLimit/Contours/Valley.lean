import DelsarteLimit.Contours.Edges
import Shared.ComplexAnalysis.Maximum

/-! # Every valley leads to the cut

The paper draws the contour of a light term in the `t`-plane. Here we only show that a contour exists. Think of the
height of the term as a landscape, flooded up to a level below the saddle. The height is harmonic, so by the minimum
principle every lake touches the boundary. It cannot touch the real axis, where the saddle is the lowest point. If it
touches an edge, it follows that edge downhill to the cut. -/

open Set Metric Real Filter Topology InnerProductSpace

namespace DelsarteLimit

/-- The integral from `q` to the cut is bounded by the values of the integrand on `S`, as it is if `S` contains a path
of length `L`. -/
def Drains (σ : ℝ) (S : Set ℂ) (q : ℂ) : Prop :=
  ∃ L, ∀ a b f K, Integrand σ a b f → (∀ p ∈ S, ‖f p‖ ≤ K) → |fluxFrom σ f q| ≤ L * K

/-- The part of the landscape `u` below the level `c`. Its components are the lakes. -/
def flooded (u : ℂ → ℝ) (c : ℝ) : Set ℂ := {z ∈ quarter | u z < c}

variable {σ c : ℝ} {S : Set ℂ} {p q : ℂ} {u : ℂ → ℝ}

theorem drains_of_mem_cut (hσ : σ ∈ Ioc 0 1) (hq : q ∈ cut σ) : Drains σ S q :=
  ⟨0, fun a b f K hf _ => by simp [hf.fluxFrom_cut hσ hq]⟩

/-- A point drains if a segment in `S` joins it to one that does. -/
theorem Drains.of_segment (h : Drains σ S q) (hσ : σ ∈ Ioc 0 1) (hS : ∀ z ∈ S, z ∈ quarter ∧ 0 < z.im)
    (seg : ∀ t ∈ Icc (0 : ℝ) 1, p + t * (q - p) ∈ S) : Drains σ S p := by
  obtain ⟨L, hL⟩ := h
  have hp := hS p (by simpa using seg 0 (by simp))
  have hq := hS q (by simpa using seg 1 (by simp))
  refine ⟨‖q - p‖ + L, fun a b f K hf bound => ?_⟩
  have step := hf.abs_fluxFrom_le hσ (mem_region_of_im_pos hp.1 hp.2) (mem_region_of_im_pos hq.1 hq.2)
    fun t ht => bound _ (seg t ht)
  linarith [hL a b f K hf bound]

theorem im_pos_of_flooded (dry : ∀ x ∈ Icc (0 : ℝ) 1, c ≤ u x) (hq : q ∈ flooded u c) : 0 < q.im := by
  refine hq.1.2.1.lt_of_ne fun real => hq.2.not_ge ?_
  rw [show q = q.re from Complex.ext rfl real.symm]
  exact dry _ (re_mem_of_mem_quarter hq.1)

/-- Nearby points of a lake drain together. -/
theorem eventually_drains_iff (hσ : σ ∈ Ioc 0 1) (cont : ContinuousOn u quarter) (dry : ∀ x ∈ Icc (0 : ℝ) 1, c ≤ u x)
    (hq : q ∈ flooded u c) : ∀ᶠ p in 𝓝[quarter] q, Drains σ (flooded u c) p ↔ Drains σ (flooded u c) q := by
  obtain ⟨r, hr, wet⟩ := Metric.mem_nhdsWithin_iff.1 ((cont q hq.1).tendsto.eventually_lt_const hq.2)
  have link {v w} (hv : v ∈ ball q r ∩ quarter) (hw : w ∈ ball q r ∩ quarter) (h : Drains σ (flooded u c) w) :
      Drains σ (flooded u c) v := by
    refine h.of_segment hσ (fun z hz => ⟨hz.1, im_pos_of_flooded dry hz⟩) fun t ht => ?_
    have mem := segment_mem_quarter hv.2 hw.2 ht
    exact ⟨mem, wet ⟨(convex_ball q r).add_ofReal_mul_sub_mem hv.1 hw.1 ht, mem⟩⟩
  have centre : q ∈ ball q r ∩ quarter := ⟨mem_ball_self hr, hq.1⟩
  exact Metric.mem_nhdsWithin_iff.2 ⟨r, hr, fun p hp => ⟨link centre hp, link hp centre⟩⟩

/-- Locally, a harmonic function is the real part of a holomorphic one. -/
theorem touchedFromBelow_of_harmonicAt (h : HarmonicAt u q) : TouchedFromBelow u q := by
  obtain ⟨r, hr, near⟩ := eventually_nhds_iff_ball.1 h.eventually
  obtain ⟨F, hF, re⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq near
  exact ⟨F, (hF q (mem_ball_self hr)).continuousAt, re (mem_ball_self hr), eventually_of_mem (ball_mem_nhds q hr)
    fun w hw => ⟨(re hw).le, fun _ => ⟨_, (hF w hw).differentiableAt.hasDerivAt⟩⟩⟩

/-- The minimum principle: every lake of a harmonic landscape touches the boundary. So a locally constant property that
holds wherever the water touches the boundary holds on all the lakes. -/
theorem lake_reaches_boundary {P : ℂ → Prop} (cont : ContinuousOn u quarter) (harmonic : HarmonicOnNhd u openQuarter)
    (const : ∀ z ∈ flooded u c, ∀ᶠ w in 𝓝[quarter] z, P w ↔ P z)
    (boundary : ∀ z ∈ flooded u c, z ∉ openQuarter → P z) (hq : q ∈ flooded u c) : P q := by
  classical
  -- Consider the depth of those lakes where the property fails.
  let depth (z : ℂ) := if P z then 0 else max (c - u z) 0
  have eq {z} (low : u z < c) (fails : ¬ P z) : depth z = c - u z := by simp [depth, fails, low.le]
  have continuous : ContinuousOn depth quarter := fun z hz => by
    have all : Tendsto (fun z => max (c - u z) 0) (𝓝[quarter] z) (𝓝 (max (c - u z) 0)) :=
      (tendsto_const_nhds.sub (cont z hz).tendsto).max tendsto_const_nhds
    show Tendsto depth _ (𝓝 (if P z then 0 else max (c - u z) 0))
    rcases lt_or_ge (u z) c with low | high
    · split_ifs with h
      · exact tendsto_nhds_of_eventually_eq ((const z ⟨hz, low⟩).mono fun w same => ite_eq_left (same.2 h))
      · exact all.congr' ((const z ⟨hz, low⟩).mono fun w same => (ite_eq_right (mt same.1 h)).symm)
    · rw [max_eq_right (sub_nonpos.2 high)] at all ⊢
      rw [ite_self]
      refine squeeze_zero (fun w => ?_) (fun w => ?_) all <;> (simp only [depth]; split_ifs <;> simp)
  -- Where the depth is positive, we are in the interior and the depth is subharmonic.
  have subharmonic (z) (hz : z ∈ quarter) (pos : 0 < depth z) : quarter ∈ 𝓝 z ∧ TouchedFromBelow depth z := by
    have fails : ¬ P z := fun h => by simp [depth, h] at pos
    have low : u z < c := by simpa [depth, fails] using pos
    have inside : z ∈ openQuarter := by_contra fun out => fails (boundary z ⟨hz, low⟩ out)
    have nhd : quarter ∈ 𝓝 z := mem_of_superset (isOpen_openQuarter.mem_nhds inside) openQuarter_subset_quarter
    obtain ⟨F, contF, touch, below⟩ := touchedFromBelow_of_harmonicAt ((harmonicAt_const c).sub (harmonic z inside))
    refine ⟨nhd, F, contF, touch.trans (eq low fails).symm, ?_⟩
    filter_upwards [below, nhd, eventually_nhdsWithin_iff.1 (const z ⟨hz, low⟩)] with w hw mem same
    exact ⟨(hw.1.trans (le_max_left _ 0)).trans_eq (ite_eq_right (mt (same mem).1 fails)).symm, hw.2⟩
  -- So the depth is nowhere positive.
  by_contra fails
  linarith [isCompact_quarter.le_of_touchedFromBelow continuous subharmonic q hq.1, eq hq.2 fails, hq.2]

/-- In a harmonic landscape that falls along both edges and is dry on the real axis, every lake drains. -/
theorem drains_of_flooded (hσ : σ ∈ Ioc 0 1) (cont : ContinuousOn u quarter)
    (harmonic : HarmonicOnNhd u openQuarter) (dry : ∀ x ∈ Icc (0 : ℝ) 1, c ≤ u x)
    (falls : ∀ e : Edge, AntitoneOn (fun θ => u (e.path θ)) (Icc 0 (e.maxFreq σ))) (hq : q ∈ flooded u c) :
    Drains σ (flooded u c) q := by
  refine lake_reaches_boundary cont harmonic (fun _ => eventually_drains_iff hσ cont dry) (fun z hz out => ?_) hq
  obtain cut | ⟨e, θ, hθ, rfl⟩ := (boundary_cases hσ hz.1 (im_pos_of_flooded dry hz)).resolve_left out
  · exact drains_of_mem_cut hσ cut
  -- The rest of the edge is under water too, and ends on the cut.
  have sub : Icc θ (e.maxFreq σ) ⊆ Icc 0 (e.maxFreq σ) := Icc_subset_Icc_left hθ.1
  refine (isPreconnected_Icc.induction₂
    (fun θ φ => Drains σ (flooded u c) (e.path φ) ↔ Drains σ (flooded u c) (e.path θ))
    (fun φ hφ => ?_) (fun _ _ _ _ _ _ h h' => h'.trans h) (fun _ _ _ _ => Iff.symm) (left_mem_Icc.2 hθ.2)
    (right_mem_Icc.2 hθ.2)).1 (drains_of_mem_cut hσ (e.path_maxFreq_mem_cut hσ))
  have wet : e.path φ ∈ flooded u c := ⟨e.path_mem_quarter (sub hφ), (falls e hθ (sub hφ) hφ.1).trans_lt hz.2⟩
  have along : Tendsto e.path (𝓝[Icc θ (e.maxFreq σ)] φ) (𝓝[quarter] e.path φ) := tendsto_nhdsWithin_iff.2
    ⟨e.continuousOn_path_freq.mono sub φ hφ, mem_of_superset self_mem_nhdsWithin fun _ h => e.path_mem_quarter (sub h)⟩
  exact along.eventually (eventually_drains_iff hσ cont dry wet)

end DelsarteLimit
