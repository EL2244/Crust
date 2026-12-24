import ThresholdCircuits.Geometry.Flat
import ThresholdCircuits.Geometry.TreePoincare

/-!
# The plane or a tree

Two geodesics from a point make an angle, and under a strong microscope they look like two rays in the plane. If the
angle is neither 0 nor `π`, then the plane is an obstruction. Otherwise geodesics only ever branch as in a tree, and the
four-point condition follows. The paper finds its plane as a tangent plane of a Lipschitz disc; this route needs no
derivatives.
-/

noncomputable section

namespace ThresholdCircuits.Geometry

open Filter Topology

variable {V V' : Type} {S : System} {ρ : V → V → ℝ} {m x y z : V} {A B : ℝ → V} {s u : ℝ}

/-- The cosine of the angle at `m` of a plane triangle with the same sides as `m x y`. -/
def cosine (ρ : V → V → ℝ) (m x y : V) : ℝ := (ρ m x ^ 2 + ρ m y ^ 2 - ρ x y ^ 2) / (2 * (ρ m x * ρ m y))

/-- The angle gets smaller as the two points move towards `m`. -/
theorem cosine_le (h : S.IsObstruction ρ) {x' y' : V} (px : 0 < ρ m x') (py : 0 < ρ m y') (hx : ρ m x' + ρ x' x = ρ m x)
    (hy : ρ m y' + ρ y' y = ρ m y) : cosine ρ m x y ≤ cosine ρ m x' y' := by
  have one {x x' y : V} (px : 0 < ρ m x') (py : 0 < ρ m y) (hx : ρ m x' + ρ x' x = ρ m x) :
      cosine ρ m x y ≤ cosine ρ m y x' := by
    have stewart := h.stewart hx.le y
    have := h.metric.nonneg x' x
    rw [h.metric.symm y m, h.metric.symm y x] at stewart
    rw [cosine, cosine, ← hx, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left stewart py.le]
  exact (one px (by linarith [h.metric.nonneg y' y]) hx).trans (one py px hy)

/-- A geodesic from `m` to `y`, with unit speed. -/
structure IsRay (ρ : V → V → ℝ) (m y : V) (A : ℝ → V) : Prop where
  pos : 0 < ρ m y
  left : ∀ s ∈ Set.Ioc 0 (ρ m y), ρ m (A s) = s
  right : ∀ s ∈ Set.Ioc 0 (ρ m y), ρ m (A s) + ρ (A s) y = ρ m y
  along : ∀ s ∈ Set.Ioc 0 (ρ m y), ∀ s' ∈ Set.Ioc 0 (ρ m y), ρ (A s) (A s') = |s' - s|

theorem Geodesics.exists_ray {ρ' : V' → V' → ℝ} {ι γ} (geo : Geodesics ρ ρ' ι γ) (pos : 0 < ρ m y) :
    ∃ A, IsRay ρ' (ι m) (ι y) A := by
  have mem {s} (hs : s ∈ Set.Ioc 0 (ρ' (ι m) (ι y))) : s / ρ m y ∈ Set.Icc 0 1 :=
    unitInterval.div_mem hs.1.le pos.le (geo.old m y ▸ hs.2)
  refine ⟨fun s => γ m y (s / ρ m y), by rwa [geo.old], fun s hs => ?_, fun s hs => ?_, fun s hs s' hs' => ?_⟩
  · rw [geo.left _ _ _ (mem hs), div_mul_cancel₀ _ pos.ne']
  · rw [geo.left _ _ _ (mem hs), geo.right _ _ _ (mem hs), geo.old]
    ring
  · rw [geo.along _ _ _ (mem hs) _ (mem hs'), ← sub_div, abs_div, abs_of_pos pos, div_mul_cancel₀ _ pos.ne']

namespace IsRay

theorem away (ray : IsRay ρ m y A) (hs : s ∈ Set.Ioc 0 (ρ m y)) : 0 < ρ m (A s) := hs.1.trans_eq (ray.left s hs).symm

theorem between (ray : IsRay ρ m y A) (hs : s ∈ Set.Ioc 0 (ρ m y)) (hu : u ∈ Set.Ioc 0 (ρ m y)) (le : s ≤ u) :
    ρ m (A s) + ρ (A s) (A u) = ρ m (A u) := by
  rw [ray.left s hs, ray.left u hu, ray.along s hs u hu, abs_of_nonneg (sub_nonneg.2 le), add_sub_cancel]

end IsRay

theorem eventually_div_mem (hs : 0 < s) (hu : 0 < u) : ∀ᶠ n : ℕ in atTop, s / n ∈ Set.Ioc 0 u := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat s).eventually_lt_const hu] with n hn lt
  exact ⟨div_pos hs (Nat.cast_pos.2 hn), lt.le⟩

/-- The cosines at `m` between a point on the way to `y` and a point on the way to `z`. -/
def rayCosines (ρ : V → V → ℝ) (m y z : V) (A B : ℝ → V) : Set ℝ :=
  {k | ∃ s ∈ Set.Ioc 0 (ρ m y), ∃ u ∈ Set.Ioc 0 (ρ m z), k = cosine ρ m (A s) (B u)}

/-- Magnified, two geodesics become a wedge. Its cosine `c` is the supremum of the cosines. -/
theorem exists_wedge (h : S.IsObstruction ρ) (rayA : IsRay ρ m y A) (rayB : IsRay ρ m z B) {c : ℝ}
    (sup : IsLUB (rayCosines ρ m y z A B) c) :
    ∃ (V' : Type) (ρ' : V' → V' → ℝ) (A' B' : ℝ → V'), S.IsObstruction ρ' ∧ IsWedge ρ' c A' B' := by
  have same {y A} (ray : IsRay ρ m y A) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
      Tendsto (fun n : ℕ => (n * ρ (A (s / n)) (A (u / n))) ^ 2) atTop (𝓝 ((s - u) ^ 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_div_mem hs ray.pos, eventually_div_mem hu ray.pos, eventually_gt_atTop 0] with n ms mu hn
    have : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [ray.along _ ms _ mu, mul_pow, sq_abs]
    field
  have cross {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
      Tendsto (fun n : ℕ => (n * ρ (A (s / n)) (B (u / n))) ^ 2) atTop (𝓝 (s ^ 2 + u ^ 2 - 2 * s * u * c)) := by
    have lim : Tendsto (fun n : ℕ => cosine ρ m (A (s / n)) (B (u / n))) atTop (𝓝 c) := by
      refine tendsto_order.2 ⟨fun k lt => ?_, fun k lt => ?_⟩
      · obtain ⟨_, ⟨s', hs', u', hu', rfl⟩, lt⟩ := (lt_isLUB_iff sup).1 lt
        filter_upwards [eventually_div_mem hs hs'.1, eventually_div_mem hu hu'.1, eventually_div_mem hs rayA.pos,
          eventually_div_mem hu rayB.pos] with n les leu ms mu
        exact lt.trans_le
          (cosine_le h (rayA.away ms) (rayB.away mu) (rayA.between ms hs' les.2) (rayB.between mu hu' leu.2))
      · filter_upwards [eventually_div_mem hs rayA.pos, eventually_div_mem hu rayB.pos] with n ms mu
        exact (sup.1 ⟨_, ms, _, mu, rfl⟩).trans_lt lt
    refine (tendsto_const_nhds.sub (lim.const_mul (2 * s * u))).congr' ?_
    filter_upwards [eventually_div_mem hs rayA.pos, eventually_div_mem hu rayB.pos, eventually_gt_atTop 0]
      with n ms mu hn
    have : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [cosine, rayA.left _ ms, rayB.left _ mu]
    generalize ρ (A _) (B _) = d
    field
  let point (n : ℕ) : ℝ ⊕ ℝ → V := Sum.elim (fun t => A (Real.exp t / n)) fun t => B (Real.exp t / n)
  have converges (p q) : ∃ d, Tendsto (fun n : ℕ => n * ρ (point n p) (point n q)) atTop (𝓝 d) := by
    obtain ⟨d, lim⟩ : ∃ d, Tendsto (fun n : ℕ => (n * ρ (point n p) (point n q)) ^ 2) atTop (𝓝 d) := by
      rcases p with s | s <;> rcases q with u | u
      · exact ⟨_, same rayA s.exp_pos u.exp_pos⟩
      · exact ⟨_, cross s.exp_pos u.exp_pos⟩
      · exact ⟨_, (cross u.exp_pos s.exp_pos).congr fun n => by rw [h.metric.symm]; rfl⟩
      · exact ⟨_, same rayB s.exp_pos u.exp_pos⟩
    exact ⟨_, lim.sqrt.congr fun n => Real.sqrt_sq (mul_nonneg n.cast_nonneg (h.metric.nonneg _ _))⟩
  choose ρ' lim using converges
  refine ⟨_, ρ', fun s => .inl s.log, fun u => .inr u.log,
    .of_tendsto (.of_forall fun n => (h.comp (point n)).const_mul n.cast_nonneg) lim, ?_, ?_, ?_⟩ <;>
    refine fun s hs u hu => tendsto_nhds_unique ((lim _ _).pow 2) ?_ <;>
    simp only [point, Sum.elim_inl, Sum.elim_inr, Real.exp_log hs, Real.exp_log hu]
  · exact same rayA hs hu
  · exact same rayB hs hu
  · rw [show form c s (-u) = s ^ 2 + u ^ 2 - 2 * s * u * c by rw [form]; ring]
    exact cross hs hu

/-- If `m` lies between `x` and `y`, but not on the way from `z` to either of them, then the plane is an obstruction. -/
theorem plane_of_not_branching (h : S.IsObstruction ρ) (between : ρ m x + ρ m y ≤ ρ x y) (hx : ρ x z < ρ m x + ρ m z)
    (hy : ρ y z < ρ m y + ρ m z) : S.IsObstruction (dist : Plane → Plane → ℝ) := by
  obtain ⟨V', ρ', ι, γ, h', geo⟩ := h.exists_geodesics
  obtain ⟨C, rayC⟩ := geo.exists_ray (m := m) (y := x) (by linarith [h.metric.triangle m x z])
  obtain ⟨A, rayA⟩ := geo.exists_ray (m := m) (y := y) (by linarith [h.metric.triangle m y z])
  obtain ⟨B, rayB⟩ := geo.exists_ray (m := m) (y := z) (by linarith [h.metric.triangle m z x, h.metric.symm x z])
  simp only [← geo.old] at between hx hy
  have bent {v : V'} (pos : 0 < ρ' (ι m) v) (lt : ρ' v (ι z) < ρ' (ι m) v + ρ' (ι m) (ι z)) :
      -1 < cosine ρ' (ι m) v (ι z) := by
    rw [cosine, lt_div_iff₀ (mul_pos two_pos (mul_pos pos rayB.pos))]
    linarith [pow_lt_pow_left₀ lt (h'.metric.nonneg _ _) two_ne_zero]
  obtain ⟨k, k0, hk⟩ : ∃ k, 0 < k ∧ cosine ρ' (ι m) (ι x) (ι z) = 2 * k - 1 :=
    ⟨(cosine ρ' (ι m) (ι x) (ι z) + 1) / 2, by linarith [bent rayC.pos hx], by ring⟩
  -- The angles on the two sides of `mz` add up to at least `π`.
  have bound : 1 - k ^ 2 / 2 ∈ upperBounds (rayCosines ρ' (ι m) (ι y) (ι z) A B) := by
    rintro _ ⟨s, hs, u, hu, rfl⟩
    obtain ⟨n, es, eu, eC⟩ := ((eventually_div_mem one_pos hs.1).and
      ((eventually_div_mem one_pos hu.1).and (eventually_div_mem one_pos rayC.pos))).exists
    generalize 1 / (n : ℝ) = e at es eu eC
    have e0 := es.1
    have eA : e ∈ Set.Ioc 0 _ := ⟨e0, es.2.trans hs.2⟩
    have eB : e ∈ Set.Ioc 0 _ := ⟨e0, eu.2.trans hu.2⟩
    refine (cosine_le h' (rayA.away eA) (rayB.away eB) (rayA.between eA hs es.2) (rayB.between eB hu eu.2)).trans ?_
    have other := cosine_le h' (rayC.away eC) (rayB.away eB) (rayC.right e eC) (rayB.right e eB)
    rw [hk, cosine, rayC.left e eC, rayB.left e eB, le_div_iff₀ (by positivity)] at other
    have straight : 2 * e ≤ ρ' (C e) (B e) + ρ' (A e) (B e) := by
      linarith [rayC.left e eC, rayC.right e eC, rayA.left e eA, rayA.right e eA, h'.metric.le_add (ι x) (ι y) (C e),
        h'.metric.triangle (C e) (B e) (ι y), h'.metric.le_add (B e) (ι y) (A e)]
    have apart : k * e ≤ ρ' (A e) (B e) := le_of_mul_le_mul_left
      (by linarith [mul_le_mul_of_nonneg_left straight e0.le, sq_nonneg (ρ' (C e) (B e) - 2 * e)]) e0
    rw [cosine, rayA.left e eA, rayB.left e eB, div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (mul_pos k0 e0).le apart 2]
  have endA := Set.right_mem_Ioc.2 rayA.pos
  have endB := Set.right_mem_Ioc.2 rayB.pos
  obtain ⟨c, sup⟩ := Real.exists_isLUB (by exact ⟨_, _, endA, _, endB, rfl⟩) ⟨_, bound⟩
  have above : -1 < c := (bent rayA.pos hy).trans_le <|
    (cosine_le h' (rayA.away endA) (rayB.away endB) (rayA.right _ endA) (rayB.right _ endB)).trans
      (sup.1 ⟨_, endA, _, endB, rfl⟩)
  have below : c < 1 := by linarith only [sup.2 bound, pow_pos k0 2]
  obtain ⟨_, _, _, _, h₁, wedge⟩ := exists_wedge h' rayA rayB sup
  obtain ⟨_, _, _, h₂, filled⟩ := wedge.fill h₁
  exact filled.plane h₂ (by linarith only [mul_pos (sub_pos.2 above) (sub_pos.2 below)])

/-- **The dichotomy.** If the Euclidean plane is not an obstruction, then every obstruction is a tree metric. -/
theorem fourPoint (short : S.ShortensPlane) (h : S.IsObstruction ρ) : FourPoint ρ := by
  intro a b c d
  obtain ⟨V', ρ', ι, γ, h', geo⟩ := h.exists_geodesics
  have branch (z : V) : ∃ t ∈ Set.Icc 0 1,
      t * ρ a c = (ρ a z + ρ a c - ρ c z) / 2 ∧ ρ' (γ a c t) (ι z) ≤ ρ a z - t * ρ a c := by
    obtain ⟨t, ht, eq⟩ : ∃ t ∈ Set.Icc 0 1, t * ρ a c = (ρ a z + ρ a c - ρ c z) / 2 := by
      have lo := h.metric.le_add c z a
      have hi := h.metric.triangle a c z
      rcases (h.metric.nonneg a c).eq_or_lt with zero | pos
      · exact ⟨0, unitInterval.zero_mem, by linarith⟩
      · exact ⟨_, unitInterval.div_mem (by linarith) pos.le (by linarith), div_mul_cancel₀ _ pos.ne'⟩
    refine ⟨t, ht, eq, le_of_not_gt fun gt => ?_⟩
    have left := (h'.metric.symm _ _).trans (geo.left a c t ht)
    have right := geo.right a c t ht
    obtain ⟨σ, red⟩ := short
    obtain ⟨β, lt, le⟩ := plane_of_not_branching h' (m := γ a c t) (x := ι a) (y := ι c) (z := ι z)
      (by linarith [geo.old a c]) (by linarith [geo.old a z]) (by linarith [geo.old c z]) σ _ red
    exact not_lt.2 le lt
  obtain ⟨s, hs, es, les⟩ := branch b
  obtain ⟨t, ht, et, let'⟩ := branch d
  have path : ρ b d ≤ ρ' (γ a c s) (ι b) + (|t - s| * ρ a c + ρ' (γ a c t) (ι d)) := by
    rw [← geo.old b d, ← geo.along a c s hs t ht]
    linarith [h'.metric.le_add (ι b) (ι d) (γ a c s), h'.metric.triangle (γ a c s) (γ a c t) (ι d)]
  rcases abs_choice (t - s) with eq | eq <;> rw [eq] at path
  · exact .inr (by linarith [h.metric.symm b c])
  · exact .inl (by linarith)

end ThresholdCircuits.Geometry
