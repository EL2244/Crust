import Shared.Algebra.Graphs.Defs

/-! # Planar graphs -/

namespace SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

/-- A drawing of `G` in the plane without crossings. The vertices are distinct points, and each edge is a continuous arc
between its ends, traced as the time runs from `0` to `1`. -/
structure PlaneDrawing where
  /-- Where a vertex is drawn. -/
  point : V → ℝ × ℝ
  /-- Where an edge is drawn. Only the times from `0` to `1` matter. -/
  arc : G.edgeSet → ℝ → ℝ × ℝ
  point_injective : point.Injective
  arc_continuous : ∀ e, ContinuousOn (arc e) (Set.Icc 0 1)
  arc_ends : ∀ e, s(arc e 0, arc e 1) = e.1.map point
  /-- No arc passes through a vertex. -/
  arc_ne_point : ∀ e, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ v, arc e t ≠ point v
  /-- No arc crosses another arc, or itself. -/
  no_crossing : ∀ e e', ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ t' ∈ Set.Ioo (0 : ℝ) 1, arc e t = arc e' t' → e = e' ∧ t = t'

/-- The graph can be drawn in the plane without crossings. -/
def IsPlanar : Prop := Nonempty G.PlaneDrawing

end SimpleGraph
