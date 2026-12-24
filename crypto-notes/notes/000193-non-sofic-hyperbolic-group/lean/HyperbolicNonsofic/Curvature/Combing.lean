import HyperbolicNonsofic.Curvature.Rewriting

/-!
# The tree of straight paths

The straight paths to a base point form a spanning tree. Each edge outside the tree spans a triangle with the parent of
its first vertex, so the complex is built from the tree by attaching one triangle at a time along two of its sides. In
particular every 2-cochain is a coboundary. `Topology` uses the same tree to contract the complex to a point.
-/

namespace HyperbolicNonsofic.TriangleComplex

variable {V : Type} {Y : TriangleComplex V} {o u v w : V}

/-- The height of a vertex is its distance from the base point. -/
local notation "height" => Y.graph.dist o

/-- A tree of geodesics to `o`, which contains every edge that is oriented upwards, and to which every other edge is
tied by a triangle. -/
structure Combing (Y : TriangleComplex V) (o : V) where
  parent : V → V
  connected : Y.graph.Connected
  adj_parent : ∀ {v}, v ≠ o → Y.graph.Adj v (parent v)
  height_parent : ∀ v, Y.graph.dist o (parent v) = Y.graph.dist o v - 1
  parent_eq : ∀ {u v}, Y.Arc u v → Y.graph.dist o u < Y.graph.dist o v → parent v = u
  tri_parent : ∀ {v w}, Y.Arc v w → Y.graph.dist o w ≤ Y.graph.dist o v → parent v ≠ w → Y.Tri (parent v) v w

/-- Only one vertex has height zero. -/
theorem height_pos_of_le (connected : Y.graph.Connected) (ne : w ≠ v) (le : height w ≤ height v) : 0 < height v := by
  obtain rfl | hv := eq_or_ne v o
  exacts [(connected.pos_dist_of_ne ne.symm).trans_le le, connected.pos_dist_of_ne hv.symm]

/-- The parent of `v` is the next vertex on its straight path. From a neighbour `u` of `v`, the path through `v` is
either straight, so that `v` is the parent of `u`, or admits a move at `v`. -/
theorem SimplyConnected.exists_parent (hY : Y.SimplyConnected) (curved : Y.NonpositivelyCurved) (o : V) :
    ∃ parent : V → V, (∀ v ≠ o, Y.graph.Adj v (parent v)) ∧
      (∀ v, Y.graph.dist o (parent v) = Y.graph.dist o v - 1) ∧
      ∀ u v, Y.graph.Adj u v → parent u = v ∨ v ≠ o ∧ ∃ m, Y.Move u v (parent v) m := by
  choose path length straight using hY.exists_unique_straight curved o
  have root : path o = [] := List.eq_nil_of_length_eq_zero (by simp [length])
  let parent v := ((path v).headD (v, v)).2
  have unfolds (v) (hv : v ≠ o) : Y.graph.Adj v (parent v) ∧ path v = (v, parent v) :: path (parent v) := by
    obtain ⟨p, stop⟩ := (straight v _).2 rfl
    unfold parent
    generalize path v = l at p stop
    obtain _ | ⟨⟨a, b⟩, l⟩ := l
    · exact (hv p).elim
    obtain ⟨rfl, adj, p⟩ := p
    exact ⟨adj, congrArg _ ((straight b l).1 ⟨p, fun _ h => stop _ h.cons⟩)⟩
  refine ⟨parent, fun v hv => (unfolds v hv).1, fun v => ?_, fun u v adj => ?_⟩
  · obtain rfl | hv := eq_or_ne v o
    · simp [parent, root]
    · rw [← length, ← length v, (unfolds v hv).2]; rfl
  obtain ⟨p, stop⟩ := (straight v _).2 rfl
  by_cases moves : ∃ l, Y.Step ((u, v) :: path v) l
  · obtain ⟨l, step⟩ := moves
    obtain rfl | hv := eq_or_ne v o
    · rw [root] at step
      nomatch step
    rw [(unfolds v hv).2] at step stop
    cases step with
    | head h => exact .inr ⟨hv, _, h⟩
    | cons h => exact (stop _ h).elim
  · have : (u, v) :: path v = path u := (straight u _).1 ⟨⟨rfl, adj, p⟩, not_exists.1 moves⟩
    exact .inl (by simp [parent, ← this])

/-- **A simply connected complex of nonpositive curvature can be combed towards any vertex.** -/
theorem SimplyConnected.nonempty_combing (hY : Y.SimplyConnected) (curved : Y.NonpositivelyCurved) (o : V) :
    Nonempty (Y.Combing o) := by
  obtain ⟨parent, adj, lower, moves⟩ := hY.exists_parent curved o
  refine ⟨parent, hY.connected, adj _, lower, fun {u v} arc up => ?_, fun {v w} arc down ne => ?_⟩
  · refine (moves v u (.inr arc)).resolve_right fun ⟨hu, m, move⟩ => ?_
    have := lower u
    have := hY.connected.pos_dist_of_ne hu.symm
    cases move with
    | cancel e => subst e; omega
    | forward h => exact arc.asymm h.arc₁₂
    | backward h => have := h.arc₃₁.adj.diff_dist_adj (u := o); omega
    | flip h _ => exact arc.asymm h.arc₁₂
  · obtain rfl | ⟨-, m, move⟩ := moves w v (.inr arc)
    · have := height_pos_of_le hY.connected arc.ne.symm down
      have := lower w
      omega
    cases move with
    | cancel e => exact (ne e.symm).elim
    | forward h => exact (arc.asymm h.arc₁₂).elim
    | backward h => exact h
    | flip h _ => exact (arc.asymm h.arc₁₂).elim

namespace Combing

variable (C : Y.Combing o)

/-- A horizontal edge has a triangle beneath it. -/
theorem beneath (arc : Y.Arc v w) (level : height w = height v) :
    Y.Tri (C.parent v) v w ∧ height (C.parent v) + 1 = height v := by
  have := height_pos_of_le C.connected arc.ne.symm level.le
  have := C.height_parent v
  exact ⟨C.tri_parent arc level.le (by rintro rfl; omega), by omega⟩

/-- If the ends of a horizontal edge have different parents, a second triangle joins them. -/
theorem between_parents (arc : Y.Arc v w) (level : height w = height v) (ne : C.parent v ≠ C.parent w) :
    Y.Tri (C.parent w) w (C.parent v) := by
  obtain ⟨tri, _⟩ := C.beneath arc level
  exact C.tri_parent tri.arc₃₁ (by omega) ne.symm

include C in
/-- No triangle is horizontal, so each has an edge that is oriented upwards. -/
theorem exists_upward (curved : Y.NonpositivelyCurved) (h : Y.Tri u v w) :
    height u < height v ∨ height v < height w ∨ height w < height u := by
  by_contra horizontal
  obtain ⟨huv, hu⟩ := C.beneath h.arc₁₂ (by omega)
  obtain ⟨hwu, hw⟩ := C.beneath h.arc₃₁ (by omega)
  have side := C.between_parents h.arc₃₁ (by omega) fun e => huv.arc₁₂.asymm (e ▸ hwu.arc₃₁)
  obtain e | e := curved u h hwu.rotate.rotate side.rotate huv.rotate <;> have := congrArg height e <;> omega

variable {A : Type} [CommGroup A]

open Classical in
/-- Solve for the edges outside the tree in order of height, each from the triangle that ties it to the tree. -/
noncomputable def primitive {V : Type} {Y : TriangleComplex V} {o : V} (C : Y.Combing o) (φ : V → V → V → A)
    (v w : V) : A :=
  if Y.Tri (C.parent v) v w ∧ Y.graph.dist o (C.parent v) < Y.graph.dist o v then
    φ (C.parent v) v w / primitive C φ w (C.parent v)
  else 1
termination_by Y.graph.dist o v + Y.graph.dist o w
decreasing_by omega

theorem primitive_around (φ : V → V → V → A) (h : Y.Tri u v w) (up : height u < height v) :
    C.primitive φ u v * C.primitive φ v w * C.primitive φ w u = φ u v w := by
  have tree : C.primitive φ u v = 1 := by
    rw [primitive, ite_eq_right]
    rintro ⟨tri, _⟩
    have := tri.arc₃₁.adj.diff_dist_adj (u := o)
    omega
  rw [tree, primitive.eq_1 C φ v w, C.parent_eq h.arc₁₂ up, ite_eq_left ⟨h, up⟩]
  simp

end Combing

/-- **Every 2-cochain is a coboundary**, with coefficients in any abelian group. -/
theorem SimplyConnected.exists_primitive (hY : Y.SimplyConnected) (curved : Y.NonpositivelyCurved) {A : Type}
    [CommGroup A] (φ : V → V → V → A) (cyclic : ∀ u v w, φ v w u = φ u v w) :
    ∃ β : V → V → A, ∀ ⦃u v w⦄, Y.Tri u v w → β u v * β v w * β w u = φ u v w := by
  obtain ⟨o⟩ := hY.connected.nonempty
  obtain ⟨C⟩ := hY.nonempty_combing curved o
  refine ⟨C.primitive φ, fun u v w h => ?_⟩
  obtain up | up | up := C.exists_upward curved h
  · exact C.primitive_around φ h up
  · rw [← cyclic, ← C.primitive_around φ h.rotate up, mul_rotate]
  · rw [cyclic, ← C.primitive_around φ h.rotate.rotate up, ← mul_rotate]

end HyperbolicNonsofic.TriangleComplex
