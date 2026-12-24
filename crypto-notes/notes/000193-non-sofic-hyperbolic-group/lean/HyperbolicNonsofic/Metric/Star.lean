import HyperbolicNonsofic.Complex.Links
import HyperbolicNonsofic.Metric.Cone
import HyperbolicNonsofic.Metric.Realization

/-!
# The star of a vertex is part of a cone

The girths 8, 6 and 6 and the angles π/4, π/3 and π/3 give every cycle in a link a length of at least `2π`. The
triangles at a vertex are the tips of the sectors of the cone over its link.
-/

noncomputable section

namespace HyperbolicNonsofic.TriangleComplex

open Real Link

variable {V : Type} {Y : TriangleComplex V} {v a b : V}

/-- **The link condition** follows from the girths, since `8 · π/4 = 6 · π/3 = 2π`. -/
theorem NegativelyCurved.link_condition (h : Y.NegativelyCurved) {p : (SimpleGraph.fromRel (Y.Tri v)).Walk a a}
    (cycle : p.IsCycle) : 2 * π ≤ p.length * cornerAngle (Y.type v) := by
  obtain ⟨six, eight⟩ := (h.nonpositive v).le_length cycle
  rw [cornerAngle]
  split_ifs with zero
  · grw [← eight (h.no_hexagon v zero)]; push_cast; linarith
  · grw [← six]; push_cast; linarith

/-- The link of `v`, in which the length of an edge is the angle at `v`. -/
def NegativelyCurved.metricLink (h : Y.NegativelyCurved) (v : V) : Link V where
  Edge := Y.Tri v
  bipartite t t' := t.arc₃₁.asymm t'.arc₁₂
  α := (wedge (Y.type v)).α
  α_pos := Wedge.α_pos _
  α_lt := Wedge.α_lt _
  girth := h.link_condition

namespace Space

variable [Fintype V] [DecidableEq V] {h : Y.NegativelyCurved} {p p' : Y.Space} {c c' : (h.metricLink v).Cone}

/-- The point `p` of the open star of `v` is the point `c` of the cone: they belong to the same triangle and fold to the
same point of the plane. -/
structure Matches (p : Y.Space) (c : (h.metricLink v).Cone) : Prop where
  pos : 0 < p.val v
  mem : p.In v c.dir.a c.dir.b
  fold_eq : fold (Y.type v) p = c.fold

theorem In.fold_mem_halfPlane (hp : p.In v a b) (t : Y.Tri v a b) :
    fold (Y.type v) p ∈ (wedge (Y.type v)).halfPlane ↔ 0 < p.val v := by
  rw [fold, Barycentric.place, Wedge.point_mem_halfPlane, hp.weight_eq t]; rfl

theorem exists_matches (h : Y.NegativelyCurved) (pos : 0 < p.val v) : ∃ c : (h.metricLink v).Cone, p.Matches c := by
  obtain ⟨a, b, t, hp, -⟩ := (sameTriangle_of_support fun _ => id).at_vertex pos
  obtain ⟨r, hr, θ, hθ, e⟩ := (wedge (Y.type v)).exists_polar (p.shape.rotate (Y.type v))
  exact ⟨⟨r, hr, a, b, t, θ, hθ⟩, pos, hp, e⟩

/-- The edges of a triangle at `v` match the sides of its sector. -/
theorem Matches.sides (m : p.Matches c) : (p.val c.dir.a = 0 ↔ c.r = 0 ∨ c.dir.θ = (h.metricLink v).α) ∧
    (p.val c.dir.b = 0 ↔ c.r = 0 ∨ c.dir.θ = 0) := by
  have := (wedge (Y.type v)).weight_eq_zero c.dir.θ_mem m.fold_eq
  rwa [m.mem.weight_eq c.dir.edge] at this

/-- A point of several triangles is the same point of the cone in all their sectors. -/
theorem Matches.dist_eq_zero (m : p.Matches c) (t : Y.Tri v a b) (hp : p.In v a b) :
    dist c { c with dir := { c.dir with a, b, edge := t } } = 0 := by
  refine le_antisymm ((Cone.SameSector.dist_le ?_).trans (dist_self _).le) dist_nonneg
  have t' : Y.Tri v c.dir.a c.dir.b := c.dir.edge
  have ha : p.val c.dir.a ≠ 0 → c.dir.a = a := fun ne =>
    ((hp _ ne).resolve_left t'.arc₁₂.ne.symm).resolve_right fun e => t.arc₃₁.asymm (e ▸ t'.arc₁₂)
  have hb : p.val c.dir.b ≠ 0 → c.dir.b = b := fun ne =>
    ((hp _ ne).resolve_left t'.arc₃₁.ne).resolve_left fun e => t.arc₁₂.asymm (e ▸ t'.arc₃₁)
  simp only [ne_eq, m.sides.1, m.sides.2] at ha hb
  have := (h.metricLink v).α_pos.ne
  simp only [Cone.SameSector, SameEdge]
  grind

theorem Matches.sameTriangle (m : p.Matches c) (m' : p'.Matches c') (same : c.SameSector c') : SameTriangle p p' := by
  have := m.sides
  have := m'.sides
  by_cases tip : c.r = 0
  · exact ⟨v, _, _, c'.dir.edge, fun x hx => by have := m.mem x hx; grind, m'.mem⟩
  · unfold Cone.SameSector SameEdge at same
    exact ⟨v, _, _, c.dir.edge, m.mem, fun x hx => by have := m'.mem x hx; grind⟩

/-- From the complex to the cone. -/
theorem matchesPieces (h : Y.NegativelyCurved) (v : V) :
    MatchesPieces SameTriangle (fold (Y.type v)) (Matches (h := h) (v := v)) (wedge (Y.type v)).halfPlane where
  dist_le {p p' c c'} same m m' := by
    obtain ⟨a, b, t, hp, hp'⟩ := same.at_vertex m.pos
    refine (dist_triangle4_right c c' { c with dir := { c.dir with a, b, edge := t } }
      { c' with dir := { c'.dir with a, b, edge := t } }).trans ?_
    rw [m.dist_eq_zero t hp, m'.dist_eq_zero t hp', zero_add, zero_add, m.fold_eq, m'.fold_eq]
    exact Cone.SameSector.dist_le (.inl (.inl ⟨rfl, rfl⟩))
  extend same m mem := by
    obtain ⟨a, b, t, -, hp'⟩ := same.at_vertex m.pos
    exact exists_matches h ((hp'.fold_mem_halfPlane t).1 mem)

/-- From the cone to the complex. -/
theorem matchesPieces_symm [Fact Y.graph.Connected] (h : Y.NegativelyCurved) (v : V) :
    MatchesPieces Cone.SameSector Cone.fold (flip (Matches (h := h) (v := v))) (wedge (Y.type v)).halfPlane where
  dist_le same m m' := m.fold_eq ▸ m'.fold_eq ▸ (Matches.sameTriangle m m' same).dist_le _
  extend {_ c _} _ _ mem := by
    obtain ⟨weights, e⟩ := (wedge (Y.type v)).exists_point c.r_nonneg c.dir.θ_mem mem
    obtain ⟨p, hp, rfl⟩ := exists_in c.dir.edge weights
    exact ⟨p, (hp.fold_mem_halfPlane c.dir.edge).1 (Set.mem_of_eq_of_mem e mem), hp, e⟩

end Space

end HyperbolicNonsofic.TriangleComplex
