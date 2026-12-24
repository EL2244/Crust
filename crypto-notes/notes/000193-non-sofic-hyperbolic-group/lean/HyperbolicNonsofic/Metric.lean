import HyperbolicNonsofic.Metric.Star

/-!
# Proposition 3.4: the complex is locally CAT(−1)

The paper quotes the theorem that the link condition makes a complex locally CAT(−1) [BH, II.5]. Here it is proved for
any finite connected complex with three types of vertices and links of girths at least 8, 6 and 6. The metric is the
paper's, glued from hyperbolic triangles with angles π/4, π/3 and π/3.

Every point is in the open star of a vertex. That star is glued from the same pieces as a part of the cone over the link
(`Metric.Star`), so the two have the same short distances (`Metric.Gluing`). The cone satisfies Stewart's inequality
because the link has no cycle shorter than `2π` (`Metric.Cone`), and that inequality implies CAT(−1) (`Metric.Stewart`).
-/

namespace HyperbolicNonsofic.TriangleComplex

open Metric Link Topology

variable {V : Type} [Fintype V] [DecidableEq V] {Y : TriangleComplex V}

namespace Space

variable [Fact Y.graph.Connected] {v : V}

/-- The ball of radius `r` around `o` is isometric to a part of the cone, and there is room around it. -/
structure IsChart (h : Y.NegativelyCurved) (v : V) (o : Y.Space) (r : ℝ) : Prop where
  to_cone : ∀ p ∈ ball o r, ∃ c : (h.metricLink v).Cone, p.Matches c
  dist_le : ∀ p ∈ ball o r, ∀ p' ∈ ball o r, ∀ {c c' : (h.metricLink v).Cone}, p.Matches c → p'.Matches c' →
    dist c c' ≤ dist p p'
  back : ∀ p ∈ ball o r, ∀ {c c' : (h.metricLink v).Cone}, p.Matches c → dist c c' < 2 * r →
    (∃ p' : Y.Space, p'.Matches c') ∧ ∀ p' : Y.Space, p'.Matches c' → dist p p' ≤ dist c c'

theorem dist_lt_of_mem_ball {o p p' : Y.Space} {r : ℝ} (hp : p ∈ ball o r) (hp' : p' ∈ ball o r) :
    dist p p' < 2 * r := by
  linarith [dist_triangle_right p p' o, mem_ball.1 hp, mem_ball.1 hp']

/-- Short paths from `o` do not reach the side opposite to `v`, in the complex or in the cone. -/
theorem exists_isChart (h : Y.NegativelyCurved) {o : Y.Space} (pos : 0 < o.val v) : ∃ r > 0, IsChart h v o r := by
  have glued := isGlued Y (Y.type v)
  obtain ⟨c, m⟩ := exists_matches h pos
  obtain ⟨ε, hε, inside⟩ := isOpen_iff.1 (Wedge.isOpen_halfPlane _) _ ((m.mem.fold_mem_halfPlane c.dir.edge).2 pos)
  have room (p) (hp : p ∈ ball o (ε / 3)) : ball (fold (Y.type v) p) (2 * (ε / 3)) ⊆ (wedge (Y.type v)).halfPlane :=
    (ball_subset_ball' (by linarith [glued.dist_fold_le p o, mem_ball.1 hp])).trans inside
  exact ⟨ε / 3, by positivity, {
    to_cone := fun p hp => (glued.follow (matchesPieces h v) m inside (by linarith [mem_ball'.1 hp])).1
    dist_le := fun p hp p' hp' _ _ m m' =>
      (glued.follow (matchesPieces h v) m (room p hp) (dist_lt_of_mem_ball hp hp')).2 _ m'
    back := fun p hp _ _ m => (Cone.isGlued _).follow (matchesPieces_symm h v) m (m.fold_eq ▸ room p hp) }⟩

/-- Stewart's inequality passes from the cone to the chart. -/
theorem IsChart.stewart {h : Y.NegativelyCurved} {o y z : Y.Space} {r a b : ℝ} (chart : IsChart h v o r)
    (hy : y ∈ ball o r) (hz : z ∈ ball o r) (ha : 0 < a) (hb : 0 < b) (sum : a + b = dist y z) :
    ∃ m, ∀ x ∈ ball o r, Stewart x y m z a b := by
  choose g hg using chart.to_cone
  have isometry {p p'} (hp hp') : dist (g p hp) (g p' hp') = dist p p' :=
    have le := chart.dist_le p hp p' hp' (hg p hp) (hg p' hp')
    le.antisymm ((chart.back p hp (hg p hp) (le.trans_lt (dist_lt_of_mem_ball hp hp'))).2 p' (hg p' hp'))
  obtain ⟨c, stewart⟩ := Cone.hasStewartPoints _ (g y hy) (g z hz) ha hb (by rw [sum, isometry])
  have back (x hx) := chart.back x hx (hg x hx) <| ((stewart _).dist_le_max ha hb).trans_lt <| by
    simpa only [isometry] using max_lt (dist_lt_of_mem_ball hx hy) (dist_lt_of_mem_ball hx hz)
  obtain ⟨m, hm⟩ := (back y hy).1
  refine ⟨m, fun x hx => ?_⟩
  have := stewart (g x hx)
  rw [Stewart, isometry, isometry] at this
  exact (mul_le_mul_of_nonneg_right ((cosh_le_cosh_iff dist_nonneg dist_nonneg).2 ((back x hx).2 m hm))
    (Real.sinh_pos_iff.2 (add_pos ha hb)).le).trans this

/-! ## The metric gives the usual topology

In either topology, the points near `p` share a triangle with `p`, and on a triangle the two topologies agree. -/

theorem continuous_val (h : Y.NegativelyCurved) (v : V) : Continuous fun p : Y.Space => p.val v := by
  have weights : Continuous fun p : Y.Space => p.shape (Y.type v) := by
    have coeff (j) : Continuous fun p : Y.Space => (wedge 0).coeff (fold 0 p) j :=
      (Wedge.continuous_coeff _ j).comp (LipschitzWith.mk_one (isGlued Y 0).dist_fold_le).continuous
    have read (p : Y.Space) := (wedge 0).weight_eq (p.shape.rotate 0) (Y.type v)
    refine ((coeff (Y.type v)).div (continuous_finsetSum _ fun j _ => coeff j) fun p => (read p).1).congr fun p => ?_
    exact (read p).2.symm.trans (by simp)
  refine continuous_iff'.2 fun p ε hε => ?_
  have support (x) : ∀ᶠ q : Y.Space in 𝓝 p, 0 < p.val x → 0 < q.val x := Filter.eventually_all.2 fun pos => by
    obtain ⟨r, hr, chart⟩ := exists_isChart h pos
    exact eventually_nhds_iff_ball.2 ⟨r, hr, fun q hq => (chart.to_cone q hq).elim fun _ m => m.pos⟩
  filter_upwards [Filter.eventually_all.2 support, continuous_iff'.1 weights p ε hε] with q hq close
  exact ((sameTriangle_of_support hq).symm.dist_val_le v).trans_lt close

theorem continuous_ofRealization : Continuous (ofRealization (Y := Y)) := by
  have folded : Continuous fun p : Y.toSimplicial.realization => fold 0 (ofRealization p) :=
    (Barycentric.continuous_place 0).comp ((stdSimplex.continuous_map _).comp (continuous_subtype_val.subtype_mk _))
  refine continuous_iff'.2 fun p ε hε => ?_
  have support (x) : ∀ᶠ q in 𝓝 p, 0 < p.1 x → 0 < q.1 x :=
    Filter.eventually_all.2 fun pos => ((Y.toSimplicial.continuous_weight x).tendsto p).eventually_const_lt pos
  filter_upwards [Filter.eventually_all.2 support, continuous_iff'.1 folded p ε hε] with q hq close
  exact ((sameTriangle_of_support (p := ofRealization p) (q := ofRealization q) hq).symm.dist_le 0).trans_lt close

/-- Gluing creates no shortcut between two points of one triangle. -/
theorem SameTriangle.dist_eq {p q : Y.Space} (h : SameTriangle p q) (i : Fin 3) :
    dist p q = dist (fold i p) (fold i q) :=
  (h.dist_le i).antisymm ((isGlued Y i).dist_fold_le p q)

/-- The identity on points is a homeomorphism. -/
def homeomorph (h : Y.NegativelyCurved) : Y.toSimplicial.realization ≃ₜ Y.Space :=
  ⟨ofRealization, continuous_ofRealization, (continuous_pi (continuous_val h)).subtype_mk _⟩

theorem eq_of_dist_eq_zero (h : Y.NegativelyCurved) {p q : Y.Space} (zero : dist p q = 0) : p = q :=
  Space.ext ((Metric.inseparable_iff.2 zero).map (continuous_pi (continuous_val h))).eq

end Space

/-- The piecewise hyperbolic distance of `Metric.Realization` separates points. -/
@[reducible] noncomputable def NegativelyCurved.gluedMetric (h : Y.NegativelyCurved) [Fact Y.graph.Connected] :
    MetricSpace Y.Space :=
  { eq_of_dist_eq_zero := Space.eq_of_dist_eq_zero h }

/-- **The link condition implies that the piecewise hyperbolic metric is locally CAT(−1).** -/
theorem NegativelyCurved.locallyCATMinusOne (h : Y.NegativelyCurved) [Fact Y.graph.Connected] :
    @LocallyCATMinusOne Y.Space h.gluedMetric := fun o => by
  let := h.gluedMetric
  obtain ⟨v, ne⟩ := AbstractSimplicialComplex.exists_weight_ne_zero ⟨o.val, o.mem⟩
  obtain ⟨r, hr, chart⟩ := Space.exists_isChart h ((o.nonneg v).lt_of_ne' ne)
  exact ⟨r, hr, catMinusOne_ball fun y hy z hz _ _ => chart.stewart hy hz⟩

/-- The same, in the terms of `Definitions`. -/
theorem NegativelyCurved.hasLocallyCATMinusOneMetric (h : Y.NegativelyCurved) (connected : Y.graph.Connected) :
    Y.toSimplicial.HasLocallyCATMinusOneMetric :=
  have := Fact.mk connected
  ⟨Y.Space, h.gluedMetric, ⟨Space.homeomorph h⟩, h.locallyCATMinusOne⟩

end HyperbolicNonsofic.TriangleComplex
