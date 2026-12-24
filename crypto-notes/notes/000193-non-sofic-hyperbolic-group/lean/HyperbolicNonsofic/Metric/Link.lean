import Shared.Algebra.Graphs.Forests

/-!
# A link as a metric graph

Give every edge of a bipartite graph the length `α`, and suppose that no cycle is shorter than `2π`. Stand at a point
`c` of an edge. Whatever is within `π` lies either to the left or to the right, and not both. So the whole graph can be
wrapped onto a circle of length `2π` in a way that keeps the distances from `c` and increases no others.
-/

noncomputable section

namespace HyperbolicNonsofic

open Real

variable {V : Type}

/-- A bipartite graph with edges of length `α`, in which every cycle has length at least `2π`. The edges are directed
from one part to the other. -/
structure Link (V : Type) where
  Edge : V → V → Prop
  bipartite : ∀ {a b c}, Edge a b → ¬ Edge b c
  α : ℝ
  α_pos : 0 < α
  α_lt : α < π
  girth : ∀ {a} {p : (SimpleGraph.fromRel Edge).Walk a a}, p.IsCycle → 2 * π ≤ p.length * α

namespace Link

/-- The point of the edge `ab` at distance `θ` from `a`. A vertex has one such description for each of its edges. -/
structure Point (L : Link V) where
  (a b : V)
  edge : L.Edge a b
  θ : ℝ
  θ_mem : 0 ≤ θ ∧ θ ≤ L.α

variable {L : Link V} {c c' w w' x y z : L.Point} {ℓ ℓ' : ℝ} {a b s v : V}

theorem adj_of_edge (e : L.Edge a b) : (SimpleGraph.fromRel L.Edge).Adj a b := ⟨fun h => L.bipartite e (h ▸ e), .inl e⟩

/-- The graph without the edge `ab`. -/
abbrev cut (L : Link V) (a b : V) : SimpleGraph V := (SimpleGraph.fromRel L.Edge).deleteEdges {s(a, b)}

/-! ## Paths -/

/-- The two points are on the same edge, or describe the same vertex. -/
def SameEdge (x y : L.Point) : Prop :=
  x.a = y.a ∧ x.b = y.b ∨ x.a = y.a ∧ x.θ = 0 ∧ y.θ = 0 ∨ x.b = y.b ∧ x.θ = L.α ∧ y.θ = L.α

theorem SameEdge.symm (h : SameEdge x y) : SameEdge y x := by unfold SameEdge at *; grind

/-- There is a path of length at most `ℓ` from `x` to `y`. -/
inductive Path (x : L.Point) : L.Point → ℝ → Prop
  | nil {ℓ : ℝ} : 0 ≤ ℓ → Path x x ℓ
  | snoc {y z : L.Point} {ℓ ℓ' : ℝ} : Path x y ℓ → SameEdge y z → ℓ + |y.θ - z.θ| ≤ ℓ' → Path x z ℓ'

theorem Path.mono (p : Path x y ℓ) (h : ℓ ≤ ℓ') : Path x y ℓ' := by
  cases p with
  | nil le => exact .nil (le.trans h)
  | snoc p near le => exact p.snoc near (le.trans h)

theorem SameEdge.path (h : SameEdge x y) : Path x y |x.θ - y.θ| := (Path.nil le_rfl).snoc h (zero_add _).le

theorem Path.trans (p : Path x y ℓ) (q : Path y z ℓ') : Path x z (ℓ + ℓ') := by
  induction q with
  | nil le => exact p.mono (by linarith)
  | snoc _ near le ih => exact ih.snoc near (by linarith)

theorem Path.symm (p : Path x y ℓ) : Path y x ℓ := by
  induction p with
  | nil le => exact .nil le
  | snoc _ near le ih => exact (near.symm.path.trans ih).mono (by rwa [abs_sub_comm, add_comm])

/-- There is a path of length at most `ℓ` from `x` to the vertex `v`, and so onwards along every edge at `v`. -/
def Reaches (x : L.Point) (v : V) (ℓ : ℝ) : Prop :=
  ∀ w : L.Point, (w.a = v → Path x w (ℓ + w.θ)) ∧ (w.b = v → Path x w (ℓ + (L.α - w.θ)))

theorem Path.reaches_left (p : Path x y ℓ) : Reaches x y.a (ℓ + y.θ) := fun w => by
  refine ⟨fun e => ?_, fun e => (L.bipartite w.edge (e ▸ y.edge)).elim⟩
  let left (w : L.Point) : L.Point := { w with θ := 0, θ_mem := ⟨le_rfl, L.α_pos.le⟩ }
  exact ((p.snoc (z := left y) (.inl ⟨rfl, rfl⟩) le_rfl).snoc (z := left w) (.inr (.inl ⟨e.symm, rfl, rfl⟩))
    le_rfl).snoc (.inl ⟨rfl, rfl⟩) (by simp [left, abs_of_nonneg y.θ_mem.1, abs_of_nonneg w.θ_mem.1])

theorem Path.reaches_right (p : Path x y ℓ) : Reaches x y.b (ℓ + (L.α - y.θ)) := fun w => by
  refine ⟨fun e => (L.bipartite y.edge (e ▸ w.edge)).elim, fun e => ?_⟩
  let right (w : L.Point) : L.Point := { w with θ := L.α, θ_mem := ⟨L.α_pos.le, le_rfl⟩ }
  exact ((p.snoc (z := right y) (.inl ⟨rfl, rfl⟩) le_rfl).snoc (z := right w) (.inr (.inr ⟨e.symm, rfl, rfl⟩))
    le_rfl).snoc (.inl ⟨rfl, rfl⟩)
    (by simp [right, abs_of_nonpos (sub_nonpos.2 y.θ_mem.2), abs_of_nonneg (sub_nonneg.2 w.θ_mem.2)])

theorem Reaches.walk (h : Reaches x s ℓ) (p : (L.cut a b).Walk s v) : Reaches x v (ℓ + p.length * L.α) := by
  induction p generalizing ℓ with
  | nil => simpa using h
  | @cons s s' _ adj p ih =>
    have : Reaches x s' (ℓ + L.α) := by
      obtain e | e := adj.1.2
      · simpa using ((h ⟨s, s', e, 0, le_rfl, L.α_pos.le⟩).1 rfl).reaches_right
      · simpa using ((h ⟨s', s, e, 0, le_rfl, L.α_pos.le⟩).2 rfl).reaches_left
    convert ih this using 1
    push_cast [SimpleGraph.Walk.length_cons]
    ring

/-! ## Distances when an edge is cut -/

open Classical in
/-- The distance from `s` to `v` without the edge `ab`, or `2π` if that is less. -/
def cutDist (L : Link V) (a b s v : V) : ℝ :=
  if (L.cut a b).Reachable s v then min (2 * π) ((L.cut a b).dist s v * L.α) else 2 * π

theorem cutDist_nonneg (L : Link V) (a b s v : V) : 0 ≤ L.cutDist a b s v := by
  have := L.α_pos
  unfold cutDist
  positivity

theorem cutDist_le (p : (L.cut a b).Walk s v) : L.cutDist a b s v ≤ p.length * L.α := by
  rw [cutDist, ite_eq_left p.reachable]
  exact min_le_of_right_le (mul_le_mul_of_nonneg_right (mod_cast SimpleGraph.dist_le p) L.α_pos.le)

theorem cutDist_self (L : Link V) (a b s : V) : L.cutDist a b s s = 0 :=
  le_antisymm (by simpa using cutDist_le .nil) (cutDist_nonneg ..)

theorem exists_walk_cutDist (h : L.cutDist a b s v < 2 * π) :
    ∃ p : (L.cut a b).Walk s v, p.length * L.α = L.cutDist a b s v := by
  unfold cutDist at *
  split_ifs at * with reachable
  · obtain ⟨p, hp⟩ := reachable.exists_walk_length_eq_dist
    exact ⟨p, by rw [hp, min_eq_right (le_of_lt (by simpa using h))]⟩
  · exact (h.ne rfl).elim

theorem cutDist_adj {v'} (h : (L.cut a b).Adj v v') : L.cutDist a b s v' ≤ L.cutDist a b s v + L.α := by
  obtain lt | ge := lt_or_ge (L.cutDist a b s v) (2 * π)
  · obtain ⟨p, hp⟩ := exists_walk_cutDist lt
    simpa [add_mul, hp] using cutDist_le (p.append (.cons h .nil))
  · have : L.cutDist a b s v' ≤ 2 * π := by unfold cutDist; split_ifs <;> simp
    linarith [L.α_pos]

/-- A way round from one end of an edge to the other contains a path, which makes a cycle with that edge. -/
theorem le_length (e : L.Edge a b) (p : (L.cut a b).Walk a b) : 2 * π ≤ (p.length + 1) * L.α := by
  obtain ⟨c, cycle, short⟩ := SimpleGraph.exists_isCycle_of_walk_deleteEdge (adj_of_edge e) p
  exact (L.girth cycle).trans (mul_le_mul_of_nonneg_right (mod_cast short) L.α_pos.le)

/-- So no vertex is close to both ends of the cut edge. -/
theorem le_cutDist_add_cutDist (e : L.Edge a b) (v : V) : 2 * π ≤ L.cutDist a b a v + L.cutDist a b b v + L.α := by
  by_contra! h
  have := L.α_pos
  obtain ⟨p, hp⟩ := exists_walk_cutDist (show L.cutDist a b a v < 2 * π by linarith [L.cutDist_nonneg a b b v])
  obtain ⟨q, hq⟩ := exists_walk_cutDist (show L.cutDist a b b v < 2 * π by linarith [L.cutDist_nonneg a b a v])
  have := le_length e (p.append q.reverse)
  push_cast [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at this
  linarith

/-- The same distance, to a point of another edge. -/
def Point.cutDist (w : L.Point) (a b s : V) : ℝ :=
  min (L.cutDist a b s w.a + w.θ) (L.cutDist a b s w.b + (L.α - w.θ))

theorem Point.cutDist_nonneg (w : L.Point) (a b s : V) : 0 ≤ w.cutDist a b s :=
  le_min (add_nonneg (L.cutDist_nonneg ..) w.θ_mem.1) (add_nonneg (L.cutDist_nonneg ..) (sub_nonneg.2 w.θ_mem.2))

theorem Point.cutDist_ends (w : L.Point) (e : L.Edge a b) (h : ¬ (a = w.a ∧ b = w.b)) (s : V) :
    |L.cutDist a b s w.a - L.cutDist a b s w.b| ≤ L.α := by
  have : w.b ≠ a := fun same => L.bipartite w.edge (same ▸ e)
  have adj : (L.cut a b).Adj w.a w.b := SimpleGraph.deleteEdges_adj.2 ⟨adj_of_edge w.edge, by grind⟩
  exact abs_le.2 ⟨by linarith [cutDist_adj (s := s) adj], by linarith [cutDist_adj (s := s) adj.symm]⟩

theorem Point.le_cutDist_add_cutDist (w : L.Point) (e : L.Edge a b) (h : ¬ (a = w.a ∧ b = w.b)) :
    2 * π ≤ w.cutDist a b a + w.cutDist a b b + L.α := by
  have := w.θ_mem
  have := w.cutDist_ends e h a
  have := Link.le_cutDist_add_cutDist e w.a
  have := Link.le_cutDist_add_cutDist e w.b
  unfold Point.cutDist
  grind

theorem SameEdge.cutDist (near : SameEdge w w') (e : L.Edge a b) (h : ¬ (a = w.a ∧ b = w.b))
    (h' : ¬ (a = w'.a ∧ b = w'.b)) (s : V) : |w.cutDist a b s - w'.cutDist a b s| ≤ |w.θ - w'.θ| := by
  have := w.cutDist_ends e h s
  have := w'.cutDist_ends e h' s
  unfold Point.cutDist
  rcases near with near | near | near <;> grind

theorem Reaches.path (h : Reaches x s ℓ) (lt : w.cutDist a b s < 2 * π) : Path x w (ℓ + w.cutDist a b s) := by
  have reaches {v} (lt : L.cutDist a b s v < 2 * π) : Reaches x v (ℓ + L.cutDist a b s v) :=
    let ⟨p, hp⟩ := exists_walk_cutDist lt; hp ▸ h.walk p
  obtain ⟨_, _⟩ := w.θ_mem
  rw [Point.cutDist, min_def] at *
  split_ifs at * <;> rw [← add_assoc]
  exacts [(reaches (by linarith) w).1 rfl, (reaches (by linarith) w).2 rfl]

/-! ## Wrapping the graph onto a circle -/

open Classical in
/-- The position of `w` on the circle `[-π, π]`, as seen from `c`: its distance, taken negative if the way to it leaves
the edge of `c` on the left. All that is far from `c` goes to `π`. -/
def position (c w : L.Point) : ℝ :=
  if c.a = w.a ∧ c.b = w.b then w.θ - c.θ
  else if c.θ + w.cutDist c.a c.b c.a < π then -(c.θ + w.cutDist c.a c.b c.a)
  else min π (L.α - c.θ + w.cutDist c.a c.b c.b)

@[simp] theorem position_self (c : L.Point) : position c c = 0 := by simp [position]

theorem abs_position_le (c w : L.Point) : |position c w| ≤ π := by
  have := c.θ_mem
  have := w.θ_mem
  have := L.α_lt
  have := w.cutDist_nonneg c.a c.b c.a
  have := w.cutDist_nonneg c.a c.b c.b
  unfold position
  grind

/-- A position other than `±π` is the length of a path. -/
theorem path_position (h : |position c w| < π) : Path c w |position c w| := by
  obtain ⟨_, _⟩ := c.θ_mem
  have := pi_pos
  unfold position at *
  split_ifs at * with same left
  · exact abs_sub_comm c.θ w.θ ▸ SameEdge.path (.inl same)
  · exact ((Path.nil le_rfl).reaches_left.path (a := c.a) (b := c.b) (by linarith)).mono
      (by rw [zero_add, abs_neg]; exact le_abs_self _)
  · have right : L.α - c.θ + w.cutDist c.a c.b c.b < π := by simpa using lt_of_abs_lt h
    exact ((Path.nil le_rfl).reaches_right.path (a := c.a) (b := c.b) (by linarith)).mono
      (by rw [zero_add, min_eq_right right.le]; exact le_abs_self _)

/-- Moving the point of view along its edge turns the circle. -/
theorem position_shift (ha : c'.a = c.a) (hb : c'.b = c.b) (h : |position c w| + |c.θ - c'.θ| < π) :
    position c' w = position c w + c.θ - c'.θ := by
  have := w.le_cutDist_add_cutDist c.edge
  simp only [position, ha, hb] at h ⊢
  grind

/-- The ends of the edge of `c` have the same position in all their descriptions. -/
theorem SameEdge.position_eq (near : SameEdge w w') (h : c.a = w.a ∧ c.b = w.b) : position c w' = w'.θ - c.θ := by
  by_cases h' : c.a = w'.a ∧ c.b = w'.b
  · exact ite_eq_left h'
  have : w'.θ = 0 ∧ w'.cutDist c.a c.b c.a ≤ 0 ∨ w'.θ = L.α ∧ w'.cutDist c.a c.b c.b ≤ 0 := by
    obtain same | ⟨e, -, hθ⟩ | ⟨e, -, hθ⟩ := near
    · exact (h' ⟨h.1.trans same.1, h.2.trans same.2⟩).elim
    · exact .inl ⟨hθ, min_le_of_left_le (by simp [← e, h.1, hθ, cutDist_self])⟩
    · exact .inr ⟨hθ, min_le_of_right_le (by simp [← e, h.2, hθ, cutDist_self])⟩
  have := c.θ_mem
  have := L.α_lt
  have := w'.cutDist_nonneg c.a c.b c.a
  have := w'.cutDist_nonneg c.a c.b c.b
  have := w'.le_cutDist_add_cutDist c.edge h'
  rw [position, ite_eq_right h']
  grind

/-- Between two points of the circle one can go either way round. -/
theorem dist_circle_le {s t : ℝ} (hs : |s| ≤ π) (ht : |t| ≤ π) :
    dist (s : AddCircle (2 * π)) t ≤ min |s - t| (2 * π - |s - t|) := by
  have direct (s t : ℝ) : dist (s : AddCircle (2 * π)) t ≤ |s - t| := by
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  have forward := direct (s + 2 * π) t
  have backward := direct s (t + 2 * π)
  rw [AddCircle.coe_add_period] at forward backward
  exact le_min (direct s t) ((le_min forward backward).trans (by clear * - hs ht; grind))

theorem SameEdge.dist_position_le (near : SameEdge w w') (c : L.Point) :
    dist (position c w : AddCircle (2 * π)) (position c w') ≤ |w.θ - w'.θ| := by
  refine (dist_circle_le (abs_position_le c w) (abs_position_le c w')).trans ?_
  by_cases h : c.a = w.a ∧ c.b = w.b
  · exact min_le_of_left_le (by rw [near.position_eq h, position, ite_eq_left h, sub_sub_sub_cancel_right])
  by_cases h' : c.a = w'.a ∧ c.b = w'.b
  · exact min_le_of_left_le (by rw [near.symm.position_eq h', position, ite_eq_left h', sub_sub_sub_cancel_right])
  have := abs_le.1 (near.cutDist c.edge h h' c.a)
  have := abs_le.1 (near.cutDist c.edge h h' c.b)
  have := w.le_cutDist_add_cutDist c.edge h
  have := w'.le_cutDist_add_cutDist c.edge h'
  simp only [position, ite_eq_right h, ite_eq_right h']
  generalize |w.θ - w'.θ| = δ at *
  split_ifs <;> grind

/-- Wrapping increases no distance. -/
theorem Path.dist_position_le (p : Path w w' ℓ) (c : L.Point) :
    dist (position c w : AddCircle (2 * π)) (position c w') ≤ ℓ := by
  induction p with
  | nil le => rwa [dist_self]
  | snoc _ near le ih => exact (dist_triangle ..).trans ((add_le_add ih (near.dist_position_le c)).trans le)

end Link

end HyperbolicNonsofic
