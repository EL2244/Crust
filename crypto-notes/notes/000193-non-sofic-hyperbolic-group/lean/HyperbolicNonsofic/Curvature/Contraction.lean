import HyperbolicNonsofic.Curvature.Combing
import HyperbolicNonsofic.Hyperbolicity

/-!
# Negative curvature makes the spheres around the base point contract

Take three consecutive vertices on a sphere and follow them down the tree. For as long as the outer two stay apart, the
three paths bound two strips of triangles side by side, and each vertex of the middle path is surrounded by a ring of
six triangles. The middle path runs through the three types in turn, and at type 0 there is no such ring. So the strips
end within four steps, and a graph whose spheres contract like this is hyperbolic.
-/

namespace HyperbolicNonsofic.TriangleComplex

variable {V : Type} {Y : TriangleComplex V} {o x y z : V}

/-- The height of a vertex is its distance from the base point. -/
local notation "height" => Y.graph.dist o

theorem Near.dist_le (h : Y.Near x y) : Y.graph.dist x y ≤ 1 := by
  obtain rfl | h := h
  exacts [by simp, graph_dist_le_one_of_adj h]

/-- An edge whose ends have the same height. -/
structure Horizontal (Y : TriangleComplex V) (o x y : V) : Prop where
  adj : Y.graph.Adj x y
  level : Y.graph.dist o x = Y.graph.dist o y

/-- The horizontal path `xyz` has ends that are not near each other. -/
structure Wide (Y : TriangleComplex V) (o x y z : V) : Prop where
  left : Y.Horizontal o x y
  right : Y.Horizontal o z y
  apart : ¬ Y.Near x z

namespace Combing

variable (C : Y.Combing o)

theorem near_parent (x : V) : Y.Near x (C.parent x) := by
  obtain rfl | hx := eq_or_ne x o
  · exact .inl (C.connected.dist_eq_zero_iff.1 (by simp [C.height_parent]))
  · exact .inr (C.adj_parent hx)

/-- Every lower neighbour is near the parent. -/
theorem near_parent_of_lower (adj : Y.graph.Adj x y) (lower : height x < height y) : Y.Near x (C.parent y) := by
  obtain arc | arc := adj
  · exact .inl (C.parent_eq arc lower).symm
  · exact or_iff_not_imp_left.2 fun ne => (C.tri_parent arc lower.le (Ne.symm ne)).arc₃₁.adj

theorem near_parents_of_arc (arc : Y.Arc x y) : Y.Near (C.parent x) (C.parent y) := by
  obtain up | level | down := lt_trichotomy (height x) (height y)
  · exact C.parent_eq arc up ▸ (C.near_parent _).symm
  · exact or_iff_not_imp_left.2 fun ne => (C.between_parents arc level.symm ne).arc₃₁.adj
  obtain e | ne := eq_or_ne (C.parent x) y
  · exact e ▸ C.near_parent _
  have := C.height_parent x
  have := arc.adj.diff_dist_adj (u := o)
  exact .inr (C.beneath (C.tri_parent arc down.le ne).arc₃₁ (by omega)).1.arc₃₁.adj

/-- Moving down the tree does not separate neighbours. -/
theorem near_parents (h : Y.Near x y) : Y.Near (C.parent x) (C.parent y) := by
  obtain rfl | h | h := h
  exacts [.inl rfl, C.near_parents_of_arc h, (C.near_parents_of_arc h).symm]

/-- A horizontal edge that does not collapse goes to a horizontal edge, and the types go down by one. -/
theorem horizontal_parents (h : Y.Horizontal o x y) (ne : C.parent x ≠ C.parent y) :
    Y.Horizontal o (C.parent x) (C.parent y) ∧ Y.type y = Y.type (C.parent y) + 1 := by
  refine ⟨⟨(C.near_parents (.inr h.adj)).resolve_left ne, by simp [C.height_parent, h.level]⟩, ?_⟩
  obtain arc | arc := h.adj
  exacts [Y.type_succ (C.between_parents arc h.level.symm ne), Y.type_succ (C.beneath arc h.level).1]

theorem wide_parents (left : Y.Horizontal o x y) (right : Y.Horizontal o z y)
    (apart : ¬ Y.Near (C.parent x) (C.parent z)) :
    Y.Wide o (C.parent x) (C.parent y) (C.parent z) ∧ Y.type y = Y.type (C.parent y) + 1 := by
  have hx := C.horizontal_parents left fun e => apart (e ▸ (C.near_parents (.inr right.adj)).symm)
  have hz := C.horizontal_parents right fun e => apart (e ▸ C.near_parents (.inr left.adj))
  exact ⟨⟨hx.1, hz.1, apart⟩, hx.2⟩

/-- The strip beneath a horizontal edge `xy` has three triangles at the parent of `y`. They lead from `y` round to its
grandparent. -/
theorem half_ring (top : Y.Horizontal o x y) (middle : Y.Horizontal o (C.parent x) (C.parent y))
    (ne : C.parent (C.parent x) ≠ C.parent (C.parent y)) :
    ∃ b, (b = x ∨ b = C.parent x) ∧ Y.Tri (C.parent y) y b ∧ Y.Tri (C.parent y) (C.parent b) b ∧
      Y.Tri (C.parent y) (C.parent b) (C.parent (C.parent y)) := by
  obtain arc | arc := top.adj
  · have h := C.between_parents arc top.level.symm middle.adj.ne
    exact ⟨_, .inr rfl, h, (C.beneath h.arc₃₁ middle.level.symm).1.rotate.rotate,
      (C.between_parents h.arc₃₁ middle.level.symm ne).rotate⟩
  · have h := C.between_parents arc top.level middle.adj.ne.symm
    exact ⟨_, .inl rfl, (C.beneath arc top.level).1, h.rotate.rotate, (C.beneath h.arc₃₁ middle.level).1.rotate⟩

/-- Two strips side by side make a ring of six triangles. -/
theorem hexagon (left : Y.Horizontal o x y) (right : Y.Horizontal o z y)
    (middle : Y.Wide o (C.parent x) (C.parent y) (C.parent z))
    (bottom : Y.Wide o (C.parent (C.parent x)) (C.parent (C.parent y)) (C.parent (C.parent z))) :
    ¬ Y.NoHexagonAt (C.parent y) := fun none => by
  obtain ⟨a, ha, a₁, a₂, a₃⟩ := C.half_ring left middle.left bottom.left.adj.ne
  obtain ⟨b, hb, b₁, b₂, b₃⟩ := C.half_ring right middle.right bottom.right.adj.ne
  -- Two vertices of the ring would coincide. But any two are at different heights or are the ends of a wide path.
  have high := height_pos_of_le C.connected bottom.left.adj.ne bottom.left.level.le
  have apart : C.parent (C.parent x) ≠ C.parent (C.parent z) := fun e => bottom.apart (.inl e)
  rcases none a₁ a₂ a₃ b₃ b₂ b₁ with e | e | e | e | e | e <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  all_goals
    have level := congrArg height e
    simp only [C.height_parent, left.level, right.level] at level high
    first | omega | exact apart (by rw [e])

/-- **Four steps down the tree turn two horizontal edges into at most one.** -/
theorem near_of_horizontal (curved : Y.NegativelyCurved) (left : Y.Horizontal o x y) (right : Y.Horizontal o z y) :
    Y.Near (C.parent^[4] x) (C.parent^[4] z) := by
  by_contra apart₄
  have apart₃ := mt C.near_parents apart₄
  have apart₂ := mt C.near_parents apart₃
  obtain ⟨wide₁, _⟩ := C.wide_parents left right (mt C.near_parents apart₂)
  obtain ⟨wide₂, _⟩ := C.wide_parents wide₁.left wide₁.right apart₂
  obtain ⟨wide₃, _⟩ := C.wide_parents wide₂.left wide₂.right apart₃
  obtain ⟨wide₄, _⟩ := C.wide_parents wide₃.left wide₃.right apart₄
  have := mt (curved.no_hexagon _) (C.hexagon left right wide₁ wide₂)
  have := mt (curved.no_hexagon _) (C.hexagon wide₁.left wide₁.right wide₂ wide₃)
  have := mt (curved.no_hexagon _) (C.hexagon wide₂.left wide₂.right wide₃ wide₄)
  omega

end Combing

/-- **A simply connected complex of negative curvature is hyperbolic.** -/
theorem SimplyConnected.isHyperbolic (hY : Y.SimplyConnected) (curved : Y.NegativelyCurved) : IsHyperbolic Y.graph := by
  obtain ⟨o⟩ := hY.connected.nonempty
  obtain ⟨C⟩ := hY.nonempty_combing curved.nonpositive o
  exact isHyperbolic_of_contraction hY.connected o C.parent 4 (fun v => (C.near_parent v).dist_le) C.height_parent
    (fun _ _ h lower => (C.near_parent_of_lower h lower).dist_le) (fun _ _ h _ => (C.near_parents (.inr h)).dist_le)
    fun _ _ _ hxy hyz hx hz => (C.near_of_horizontal curved ⟨hxy, hx⟩ ⟨hyz.symm, hz⟩).dist_le

end HyperbolicNonsofic.TriangleComplex
