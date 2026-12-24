import Shared.LinearAlgebra.Compactness
import Shared.LinearAlgebra.Derivative

/-! # Inequalities by differentiation

Mathlib's mean value theorem and its criteria for monotonicity and convexity, in the form in which a computed derivative
is at hand. An interval is a set `s` with `[s.OrdConnected]`, which Lean finds by itself for `Icc a b`, `Ioi a`, `univ`
and the like. A name with a prime asks only for continuity at the ends of the interval. -/

open Filter Topology Set

variable {f f' f'' g g' : ℝ → ℝ} {a b d x y C : ℝ} {s : Set ℝ}

/-! ## One-sided extrema -/

theorem HasDerivAt.nonpos_of_eventually_le (hf : HasDerivAt f d a) (h : ∀ᶠ x in 𝓝[>] a, f x ≤ f a) : d ≤ 0 :=
  le_of_tendsto hf.tendsto_slope_right ((h.and eventually_mem_nhdsWithin).mono fun _ h =>
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h.1) (sub_nonneg.2 (le_of_lt h.2)))

theorem HasDerivAt.nonneg_of_eventually_ge (hf : HasDerivAt f d a) (h : ∀ᶠ x in 𝓝[>] a, f a ≤ f x) : 0 ≤ d :=
  neg_nonpos.1 (hf.fun_neg.nonpos_of_eventually_le (h.mono fun _ => neg_le_neg))

/-! ## Mean values -/

/-- The mean value theorem for two points in either order. -/
theorem exists_sub_eq_mul_of_hasDerivAt (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ uIcc a b, f b - f a = f' c * (b - a) := by
  have key {a b : ℝ} (h : a < b) (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) :
      ∃ c ∈ uIcc a b, f b - f a = f' c * (b - a) := by
    rw [uIcc_of_le h.le] at hf ⊢
    obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f f' h (HasDerivAt.continuousOn hf)
      fun x hx => hf x (Ioo_subset_Icc_self hx)
    exact ⟨c, Ioo_subset_Icc_self hc, by rw [e, div_mul_cancel₀ _ (sub_pos.2 h).ne']⟩
  rcases lt_trichotomy a b with h | rfl | h
  · exact key h hf
  · exact ⟨a, left_mem_uIcc, by ring⟩
  · rw [uIcc_comm] at hf ⊢
    exact (key h hf).imp fun c hc => ⟨hc.1, by linarith [hc.2]⟩

/-- A bound on the derivative is a Lipschitz constant. -/
theorem abs_sub_le_mul_of_hasDerivAt [hs : s.OrdConnected] (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (h : ∀ x ∈ s, |f' x| ≤ C)
    (hx : x ∈ s) (hy : y ∈ s) : |f y - f x| ≤ C * |y - x| :=
  (hs.convex (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun z hz => (hf z hz).hasDerivWithinAt) h hx hy

theorem eq_of_hasDerivAt_zero [s.OrdConnected] (hf : ∀ x ∈ s, HasDerivAt f 0 x) (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  simpa [sub_eq_zero] using abs_sub_le_mul_of_hasDerivAt (f' := fun _ => 0) (C := 0) hf (by simp) hy hx

/-! ## Monotonicity -/

section

variable [hs : s.OrdConnected]

theorem monotoneOn_of_hasDerivAt_nonneg' (hc : ContinuousOn f s) (hf : ∀ x ∈ interior s, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ interior s, 0 ≤ f' x) : MonotoneOn f s :=
  monotoneOn_of_hasDerivWithinAt_nonneg hs.convex hc (fun x hx => (hf x hx).hasDerivWithinAt) h

theorem strictMonoOn_of_hasDerivAt_pos' (hc : ContinuousOn f s) (hf : ∀ x ∈ interior s, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ interior s, 0 < f' x) : StrictMonoOn f s :=
  strictMonoOn_of_hasDerivWithinAt_pos hs.convex hc (fun x hx => (hf x hx).hasDerivWithinAt) h

theorem antitoneOn_of_hasDerivAt_nonpos' (hc : ContinuousOn f s) (hf : ∀ x ∈ interior s, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ interior s, f' x ≤ 0) : AntitoneOn f s :=
  antitoneOn_of_hasDerivWithinAt_nonpos hs.convex hc (fun x hx => (hf x hx).hasDerivWithinAt) h

theorem monotoneOn_of_hasDerivAt_nonneg (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (h : ∀ x ∈ s, 0 ≤ f' x) : MonotoneOn f s :=
  monotoneOn_of_hasDerivAt_nonneg' (HasDerivAt.continuousOn hf) (fun x hx => hf x (interior_subset hx))
    fun x hx => h x (interior_subset hx)

theorem strictMonoOn_of_hasDerivAt_pos (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (h : ∀ x ∈ s, 0 < f' x) : StrictMonoOn f s :=
  strictMonoOn_of_hasDerivAt_pos' (HasDerivAt.continuousOn hf) (fun x hx => hf x (interior_subset hx))
    fun x hx => h x (interior_subset hx)

theorem antitoneOn_of_hasDerivAt_nonpos (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (h : ∀ x ∈ s, f' x ≤ 0) : AntitoneOn f s :=
  antitoneOn_of_hasDerivAt_nonpos' (HasDerivAt.continuousOn hf) (fun x hx => hf x (interior_subset hx))
    fun x hx => h x (interior_subset hx)

end

theorem le_of_hasDerivAt_nonneg' (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  rw [← interior_Icc] at hf h
  exact monotoneOn_of_hasDerivAt_nonneg' hc hf h ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

theorem lt_of_hasDerivAt_pos' (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, 0 < f' x) : f a < f b := by
  rw [← interior_Icc] at hf h
  exact strictMonoOn_of_hasDerivAt_pos' hc hf h ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

theorem ge_of_hasDerivAt_nonpos' (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, f' x ≤ 0) : f b ≤ f a := by
  rw [← interior_Icc] at hf h
  exact antitoneOn_of_hasDerivAt_nonpos' hc hf h ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

theorem le_of_hasDerivAt_nonneg (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    f a ≤ f b :=
  le_of_hasDerivAt_nonneg' hab (HasDerivAt.continuousOn hf) (fun x hx => hf x (Ioo_subset_Icc_self hx)) h

theorem lt_of_hasDerivAt_pos (hab : a < b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, 0 < f' x) :
    f a < f b :=
  lt_of_hasDerivAt_pos' hab (HasDerivAt.continuousOn hf) (fun x hx => hf x (Ioo_subset_Icc_self hx)) h

theorem ge_of_hasDerivAt_nonpos (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, f' x ≤ 0) :
    f b ≤ f a :=
  ge_of_hasDerivAt_nonpos' hab (HasDerivAt.continuousOn hf) (fun x hx => hf x (Ioo_subset_Icc_self hx)) h

/-- A function that starts lower and grows more slowly stays lower. -/
theorem le_of_hasDerivAt_le (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (ha : f a ≤ g a) (h : ∀ x ∈ Ioo a b, f' x ≤ g' x) : f b ≤ g b := by
  have := le_of_hasDerivAt_nonneg hab (fun x hx => (hg x hx).fun_sub (hf x hx)) fun x hx => sub_nonneg.2 (h x hx)
  linarith

/-! ## Convexity -/

section

variable [hs : s.OrdConnected]

/-- A function with an increasing derivative is convex. -/
theorem convexOn_of_hasDerivAt_monotoneOn' (hc : ContinuousOn f s) (hf : ∀ x ∈ interior s, HasDerivAt f (f' x) x)
    (h : MonotoneOn f' (interior s)) : ConvexOn ℝ s f :=
  (h.congr fun x hx => (hf x hx).deriv.symm).convexOn_of_deriv hs.convex hc
    fun x hx => (hf x hx).differentiableAt.differentiableWithinAt

/-- A function with a nonnegative second derivative is convex. -/
theorem convexOn_of_hasDerivAt2_nonneg' (hc : ContinuousOn f s) (hf : ∀ x ∈ interior s, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ interior s, HasDerivAt f' (f'' x) x) (h : ∀ x ∈ interior s, 0 ≤ f'' x) : ConvexOn ℝ s f :=
  convexOn_of_hasDerivWithinAt2_nonneg hs.convex hc (fun x hx => (hf x hx).hasDerivWithinAt)
    (fun x hx => (hf' x hx).hasDerivWithinAt) h

theorem concaveOn_of_hasDerivAt2_nonpos' (hc : ContinuousOn f s) (hf : ∀ x ∈ interior s, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ interior s, HasDerivAt f' (f'' x) x) (h : ∀ x ∈ interior s, f'' x ≤ 0) : ConcaveOn ℝ s f :=
  concaveOn_of_hasDerivWithinAt2_nonpos hs.convex hc (fun x hx => (hf x hx).hasDerivWithinAt)
    (fun x hx => (hf' x hx).hasDerivWithinAt) h

theorem convexOn_of_hasDerivAt2_nonneg (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ s, HasDerivAt f' (f'' x) x)
    (h : ∀ x ∈ s, 0 ≤ f'' x) : ConvexOn ℝ s f :=
  convexOn_of_hasDerivAt2_nonneg' (HasDerivAt.continuousOn hf) (fun x hx => hf x (interior_subset hx))
    (fun x hx => hf' x (interior_subset hx)) fun x hx => h x (interior_subset hx)

theorem concaveOn_of_hasDerivAt2_nonpos (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ s, HasDerivAt f' (f'' x) x)
    (h : ∀ x ∈ s, f'' x ≤ 0) : ConcaveOn ℝ s f :=
  concaveOn_of_hasDerivAt2_nonpos' (HasDerivAt.continuousOn hf) (fun x hx => hf x (interior_subset hx))
    (fun x hx => hf' x (interior_subset hx)) fun x hx => h x (interior_subset hx)

end

/-- A convex function lies above its tangents. -/
theorem ConvexOn.tangent_le (hc : ConvexOn ℝ s f) (hf : HasDerivAt f d x) (hx : x ∈ s) (hy : y ∈ s) :
    f x + d * (y - x) ≤ f y := by
  rcases lt_trichotomy x y with h | rfl | h
  · have := hc.le_slope_of_hasDerivAt hx hy h hf
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · simp
  · have := hc.slope_le_of_hasDerivAt hy hx h hf
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith

/-- A concave function lies below its tangents. -/
theorem ConcaveOn.le_tangent (hc : ConcaveOn ℝ s f) (hf : HasDerivAt f d x) (hx : x ∈ s) (hy : y ∈ s) :
    f y ≤ f x + d * (y - x) := by
  have : -f x + -d * (y - x) ≤ -f y := hc.neg.tangent_le hf.neg hx hy
  linarith
