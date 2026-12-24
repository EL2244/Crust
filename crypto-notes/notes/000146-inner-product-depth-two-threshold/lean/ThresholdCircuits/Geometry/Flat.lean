import ThresholdCircuits.Geometry.Curvature

/-!
# A flat wedge

Suppose that an obstruction contains two rays whose distances are those of two rays in the plane. Join them by
geodesics. By the CN inequality the new points are at most as far apart as in the plane, and by the same inequality they
are exactly as far apart. The wedge contains a translate of every finite set, so the Euclidean plane is an obstruction.
-/

namespace ThresholdCircuits.Geometry

open Filter Topology

variable {V : Type} {S : System} {ρ : V → V → ℝ} {c : ℝ}

/-- The squared length of `s e + u e'`, for unit vectors `e, e'` with inner product `c`. -/
def form (c s u : ℝ) : ℝ := s ^ 2 + u ^ 2 + 2 * c * s * u

/-- Two rays, at an angle with cosine `c`. -/
structure IsWedge (ρ : V → V → ℝ) (c : ℝ) (A B : ℝ → V) : Prop where
  first : ∀ s > 0, ∀ s' > 0, ρ (A s) (A s') ^ 2 = (s - s') ^ 2
  second : ∀ u > 0, ∀ u' > 0, ρ (B u) (B u') ^ 2 = (u - u') ^ 2
  cross : ∀ s > 0, ∀ u > 0, ρ (A s) (B u) ^ 2 = form c s (-u)

/-- `At p s u` gives the point `p` the coordinates `s, u`. No distance is longer than in the plane, and the segments
that lead from the first ray towards the second are geodesics of the right length. -/
structure IsFilledWedge (ρ : V → V → ℝ) (c : ℝ) (At : V → ℝ → ℝ → Prop) : Prop where
  upper : ∀ {p s u q s' u'}, At p s u → At q s' u' → ρ p q ^ 2 ≤ form c (s - s') (u - u')
  segment : ∀ s ≥ 0, ∀ u ≥ 0, ∀ α > 0, ∀ β > 0, ∃ (g : ℝ → V) (ℓ : ℝ), ℓ ^ 2 = form c α (-β) ∧
    ∀ t ∈ Set.Icc 0 1, At (g t) (s + (1 - t) * α) (u + t * β) ∧ ∀ t' ∈ Set.Icc 0 1, ρ (g t) (g t') = |t' - t| * ℓ

/-- Geodesics between the two rays fill the wedge. -/
theorem IsWedge.fill {A B : ℝ → V} (wedge : IsWedge ρ c A B) (h : S.IsObstruction ρ) :
    ∃ (V' : Type) (ρ' : V' → V' → ℝ) (At : V' → ℝ → ℝ → Prop), S.IsObstruction ρ' ∧ IsFilledWedge ρ' c At := by
  obtain ⟨V', ρ', ι, γ, h', geo⟩ := h.exists_geodesics
  have convex {a b t X Y : ℝ} {z : V'} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Set.Icc 0 1) (hX : ρ' (ι (A a)) z ^ 2 ≤ X)
      (hY : ρ' (ι (B b)) z ^ 2 ≤ Y) :
      ρ' z (γ (A a) (B b) t) ^ 2 ≤ (1 - t) * X + t * Y - t * (1 - t) * form c a (-b) := by
    have := h'.curvature (x := ι (A a)) (y := ι (B b)) (geo.old .. ▸ geo.left _ _ t ht)
      (geo.old .. ▸ geo.right _ _ t ht) z
    rw [geo.old, wedge.cross a ha b hb, h'.metric.symm z (ι _), h'.metric.symm z (ι _)] at this
    linarith [mul_le_mul_of_nonneg_left hX (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left hY ht.1]
  refine ⟨V', ρ', fun p s u => ∃ a > 0, ∃ b > 0, ∃ t ∈ Set.Icc 0 1, p = γ (A a) (B b) t ∧ s = (1 - t) * a ∧ u = t * b,
    h', ?_, fun s hs u hu α hα β hβ => ?_⟩
  · rintro _ _ _ _ _ _ ⟨a, ha, b, hb, t, ht, rfl, rfl, rfl⟩ ⟨a', ha', b', hb', t', ht', rfl, rfl, rfl⟩
    have toA := convex (z := ι (A a')) ha hb ht (by rw [geo.old, wedge.first a ha a' ha'])
      (by rw [geo.old, h.metric.symm, wedge.cross a' ha' b hb])
    have toB := convex (z := ι (B b')) ha hb ht (by rw [geo.old, wedge.cross a ha b' hb'])
      (by rw [geo.old, wedge.second b hb b' hb'])
    exact (convex ha' hb' ht' toA toB).trans_eq (by simp only [form]; ring)
  · obtain ⟨i, hi, rfl⟩ : ∃ i, 0 ≤ i ∧ i * α = s := ⟨_, div_nonneg hs hα.le, div_mul_cancel₀ _ hα.ne'⟩
    obtain ⟨j, hj, rfl⟩ : ∃ j, 0 ≤ j ∧ j * β = u := ⟨_, div_nonneg hu hβ.le, div_mul_cancel₀ _ hβ.ne'⟩
    have pos : 0 < i + j + 1 := by linarith
    have mem {t : ℝ} (ht : t ∈ Set.Icc 0 1) : (j + t) / (i + j + 1) ∈ Set.Icc 0 1 :=
      unitInterval.div_mem (add_nonneg hj ht.1) pos.le (by linarith [ht.2])
    refine ⟨fun t => γ (A ((i + j + 1) * α)) (B ((i + j + 1) * β)) ((j + t) / (i + j + 1)),
      ρ (A ((i + j + 1) * α)) (B ((i + j + 1) * β)) / (i + j + 1), ?_, fun t ht =>
      ⟨⟨_, mul_pos pos hα, _, mul_pos pos hβ, _, mem ht, rfl, by field, by field⟩, fun t' ht' => ?_⟩⟩
    · rw [div_pow, wedge.cross _ (mul_pos pos hα) _ (mul_pos pos hβ), div_eq_iff (by positivity), form, form]
      ring
    · rw [geo.along _ _ _ (mem ht) _ (mem ht'), ← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos pos]
      ring

variable {At : V → ℝ → ℝ → Prop}

/-- Follow a segment from `q` until its midpoint lies on a segment from `p`. If `p` were too close to `q`, then by the
CN inequality it would be too close to that midpoint. -/
theorem IsFilledWedge.lower (filled : IsFilledWedge ρ c At) (h : S.IsObstruction ρ) {p q : V} {s u s' u' M : ℝ}
    (hp : At p s u) (hq : At q s' u') (M0 : 0 < M) (hs : s' - M < s) (hu : u < u' + M) (room : 2 * M ≤ s') (u0 : 0 ≤ u)
    (u0' : 0 ≤ u') : form c (s - s') (u - u') ≤ ρ p q ^ 2 := by
  have same {p q : V} {s u s' u' : ℝ} (hp : At p s u) (hq : At q s' u') (es : s = s') (eu : u = u') : ρ p q = 0 := by
    simpa [es, eu, form] using filled.upper hp hq
  have zero := unitInterval.zero_mem
  have half : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have one := unitInterval.one_mem
  obtain ⟨g, ℓ, hℓ, hg⟩ := filled.segment (s' - 2 * M) (by linarith) u' u0' (2 * M) (by linarith) (2 * M) (by linarith)
  obtain ⟨g', ℓ', hℓ', hg'⟩ := filled.segment (s' - M) (by linarith) u u0 _ (sub_pos.2 hs) _ (sub_pos.2 hu)
  have whole : ρ (g 0) (g 1) = ℓ := by simpa using (hg 0 zero).2 1 one
  have mid : ρ p (g (1 / 2)) = ℓ' := by
    rw [h.metric.congr (same (hg _ half).1 (hg' 1 one).1 (by ring) (by ring)), h.metric.symm,
      h.metric.congr (same hp (hg' 0 zero).1 (by ring) (by ring))]
    simpa using (hg' 1 one).2 0 zero
  have curved := h.curvature (x := g 0) (m := g (1 / 2)) (y := g 1) (t := 1 / 2)
    (by rw [(hg 0 zero).2 _ half, whole, sub_zero, abs_of_nonneg half.1])
    (by rw [(hg _ half).2 1 one, whole, abs_of_nonneg (sub_nonneg.2 half.2)]) p
  rw [mid, whole, hℓ, hℓ', h.metric.congr (same (hg 0 zero).1 hq (by ring) (by ring))] at curved
  have far := filled.upper hp (hg 1 one).1
  simp only [form] at curved far ⊢
  linarith

/-- A filled wedge whose angle is neither 0 nor `π` contains as much of the plane as we like. -/
theorem IsFilledWedge.plane (filled : IsFilledWedge ρ c At) (h : S.IsObstruction ρ) (proper : c ^ 2 < 1) :
    S.IsObstruction (dist : Plane → Plane → ℝ) := by
  obtain ⟨s, u, coordinates⟩ : ∃ s u : Plane → ℝ, ∀ x y, dist x y ^ 2 = form c (s x - s y) (u x - u y) := by
    have pos := Real.sqrt_pos.2 (sub_pos.2 proper)
    refine ⟨fun x => x.re - c * (x.im / √(1 - c ^ 2)), fun x => x.im / √(1 - c ^ 2), fun x y => ?_⟩
    have : (x.im / √(1 - c ^ 2) - y.im / √(1 - c ^ 2)) ^ 2 * (1 - c ^ 2) = (x.im - y.im) ^ 2 := by
      rw [← sub_div, div_pow, Real.sq_sqrt (sub_pos.2 proper).le, div_mul_cancel₀ _ (sub_pos.2 proper).ne']
    simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, form]
    linarith
  have point (s u : ℝ) : ∃ p, 0 ≤ s → 1 ≤ u → At p s u := by
    obtain ⟨g, _, -, hg⟩ := filled.segment _ (abs_nonneg s) _ (abs_nonneg (u - 1)) 1 one_pos 1 one_pos
    exact ⟨g 1, fun hs hu => by
      simpa [abs_of_nonneg hs, abs_of_nonneg (sub_nonneg.2 hu)] using (hg 1 unitInterval.one_mem).1⟩
  choose P hP using point
  refine .of_tendsto (l := atTop) (.of_forall fun R : ℝ => h.comp fun x => P (s x + R) (u x + R)) fun x y =>
    tendsto_const_nhds.congr' ?_
  obtain ⟨M, M0, hs, hu⟩ :=
    ((eventually_gt_atTop 0).and ((eventually_gt_atTop (s y - s x)).and (eventually_gt_atTop (u x - u y)))).exists
  filter_upwards [eventually_ge_atTop (2 * M - s y), eventually_ge_atTop (1 - u x), eventually_ge_atTop (1 - u y)]
    with R room ux uy
  have hx := hP (s x + R) (u x + R) (by linarith) (by linarith)
  have hy := hP (s y + R) (u y + R) (by linarith) (by linarith)
  have := (filled.lower h hx hy M0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)).antisymm
    (filled.upper hx hy)
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← coordinates] at this
  exact (sq_eq_sq₀ dist_nonneg (h.metric.nonneg _ _)).1 this

end ThresholdCircuits.Geometry
