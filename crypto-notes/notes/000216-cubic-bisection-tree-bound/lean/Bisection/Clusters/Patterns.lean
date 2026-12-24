import Bisection.Clusters.Free

/-! # Patterns that make a cluster free (Appendix A, Step 3)

A pattern prescribes the colors of the first few vertices of a branch. Here are the patterns of the paper's program
`patterns.py`, and the proofs that they give free stars and pairs. -/

namespace Bisection

/-- A colored subtree at the top of a branch, or a choice between several. The index is the color of the top vertex. -/
inductive Pattern : Bool → Type
  /-- Nothing is said about the vertices behind the top one. -/
  | leaf (c : Bool) : Pattern c
  /-- The two branches behind the top vertex match `P` and `Q`, in this order. -/
  | node (c : Bool) {a b : Bool} (P : Pattern a) (Q : Pattern b) : Pattern c
  /-- The branch matches `P` or `Q`. -/
  | or {c : Bool} (P Q : Pattern c) : Pattern c

namespace Pattern

/-- In the coloring `col`, the branch of the arc `(u, i)` matches the pattern. -/
def Matches (col : Vertex → Bool) : {c : Bool} → Pattern c → Vertex → Fin 3 → Prop
  | _, leaf c, u, _ => col u = c
  | _, node c P Q, u, i => col u = c ∧ P.Matches col (u.step (i + 1)) (i + 1) ∧ Q.Matches col (u.step (i + 2)) (i + 2)
  | _, or P Q, u, i => P.Matches col u i ∨ Q.Matches col u i

variable {a b c : Bool}

/-! ## The patterns -/

/-- The two branches behind the top vertex match `P` and `Q`, in either order. -/
def mixed (c : Bool) (P : Pattern a) (Q : Pattern b) : Pattern c := or (node c P Q) (node c Q P)

/-- A vertex whose three neighbors have its color. Here and in the next three patterns, the neighbor above the branch is
understood to have the color `c`. -/
def interior (c : Bool) : Pattern c := node c (leaf c) (leaf c)

/-- A boundary vertex, whose neighbor of the other color matches `P`. -/
def boundary (c : Bool) (P : Pattern !c := leaf !c) : Pattern c := mixed c (leaf c) P

/-- An interior vertex that is not the center of a star, because it has an interior neighbor. -/
def deep (c : Bool) : Pattern c := or (node c (interior c) (interior c)) (mixed c (interior c) (boundary c))

/-- A vertex that is not the center of a star. -/
def notCenter (c : Bool) : Pattern c := or (deep c) (boundary c)

/-- A blue vertex, below a red one, that lies in no star. -/
def starless : Pattern false := node false (notCenter false) (notCenter false)

/-- A red vertex, below a blue one, that lies in no star or pair. -/
def clusterless : Pattern true := node true (deep true) (deep true)

/-! ## They mean what they should -/

variable {col : Vertex → Bool} {u v : Vertex} {i : Fin 3}

private theorem letters : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide

private theorem neighbors (adj : tree.Adj u v) (i : Fin 3) :
    v = u.step i ∨ v = u.step (i + 1) ∨ v = u.step (i + 2) := by
  obtain ⟨j, rfl⟩ := adj_iff_step.1 adj
  simpa using letters i j

namespace Matches

theorem color {P : Pattern c} (h : P.Matches col u i) : col u = c := by
  induction P with
  | leaf => exact h
  | node => exact h.1
  | or _ _ left right => exact h.elim left right

theorem not_isBoundary (h : (interior c).Matches col u i) (above : col (u.step i) = c) : ¬IsBoundary col u := by
  rintro ⟨v, ⟨adj, differ⟩, -⟩
  rw [h.color] at differ
  rcases neighbors adj i with rfl | rfl | rfl
  exacts [differ above, differ h.2.1, differ h.2.2]

theorem interior_of_deep (h : (deep c).Matches col u i) : (interior c).Matches col u i := by
  rcases h with h | h | h <;> exact ⟨h.1, h.2.1.color, h.2.2.color⟩

theorem not_isCenter (h : (notCenter c).Matches col u i) : ¬IsCenter col u := by
  intro center
  have noInterior {j} (hj : (interior c).Matches col (u.step j) j) : False :=
    hj.not_isBoundary (by simpa using h.color) (center _ (u.adj_step j)).2
  have noOther {j} (hj : col (u.step j) = !c) : False := by simpa [hj, h.color] using (center _ (u.adj_step j)).1
  rcases h with (h | h | h) | h | h
  exacts [noInterior h.2.1, noInterior h.2.1, noInterior h.2.2, noOther h.2.2, noOther h.2.1]

theorem not_inStar (h : starless.Matches col u i) (above : col (u.step i) = true) : ¬InStar col u := by
  rintro ⟨w, center, rfl | adj⟩
  · simpa [above, h.color] using (center _ (u.adj_step i)).1
  · rcases neighbors adj.symm i with rfl | rfl | rfl
    · simpa [above, h.color] using (center _ adj).1
    exacts [h.2.1.not_isCenter center, h.2.2.not_isCenter center]

theorem not_inCluster (h : clusterless.Matches col u i) (above : col (u.step i) = false) : ¬InCluster col u := by
  intro inCluster
  obtain ⟨v, adj, same, special⟩ := inCluster.exists_neighbor
  have notDeep {j} (hj : (deep true).Matches col (u.step j) j) : v ≠ u.step j := by
    rintro rfl
    exact special.elim (hj.interior_of_deep.not_isBoundary (by simpa using h.color))
      (not_isCenter (c := true) (i := j) (.inl hj))
  rcases neighbors adj i with rfl | left | right
  · simp [above, h.color] at same
  exacts [notDeep h.2.1 left, notDeep h.2.2 right]

/-- Exactly one neighbor has the other color, and it matches `P`. -/
theorem exists_other {P : Pattern !c} (h : (boundary c P).Matches col u i) (above : col (u.step i) = c) :
    ∃ j, P.Matches col (u.step j) j ∧ ∀ v, tree.Adj u v ∧ col v ≠ col u → v = u.step j := by
  rw [h.color]
  rcases h with ⟨-, same, other⟩ | ⟨-, other, same⟩ <;> refine ⟨_, other, fun v ⟨adj, differ⟩ => ?_⟩ <;>
    rcases neighbors adj i with rfl | rfl | rfl <;> first | rfl | contradiction

theorem isBoundary {P : Pattern !c} (h : (boundary c P).Matches col u i) (above : col (u.step i) = c) :
    IsBoundary col u := by
  obtain ⟨j, other, unique⟩ := h.exists_other above
  exact ⟨u.step j, ⟨u.adj_step j, by simp [other.color, h.color]⟩, unique⟩

end Matches

/-! ## Free pairs and stars -/

/-- A vertex of a free pair of the color `c`. -/
def pairEnd : (c : Bool) → Pattern c
  | true => boundary true starless
  | false => boundary false clusterless

/-- One of the three outer vertices of a free star of the color `c`. All blue stars are free. -/
def starEnd : (c : Bool) → Pattern c
  | true => pairEnd true
  | false => boundary false

/-- The center of a free star of the color `c`, with two of its outer vertices. -/
def starCenter (c : Bool) : Pattern c := node c (starEnd c) (starEnd c)

theorem Matches.of_pairEnd (h : (pairEnd c).Matches col u i) (above : col (u.step i) = c) :
    IsBoundary col u ∧ ¬GivesWay col u := by
  have color := h.color
  cases c
  all_goals
    refine ⟨isBoundary h above, fun ⟨v, adj, differ, reason⟩ => ?_⟩
    obtain ⟨j, other, unique⟩ := exists_other h above
    rw [unique v ⟨adj, differ⟩, color] at reason
  · exact not_inCluster other (by simpa using color) reason.1
  · exact not_inStar other (by simpa using color) reason

/-- The patterns for a pair give a free pair. -/
theorem free_pair (h : (pairEnd c).Matches col u i) (h' : (pairEnd c).Matches col (u.step i) i) :
    col ∈ freeOfColor c {u, u.step i} := by
  have atU := h.of_pairEnd h'.color
  have atV := h'.of_pairEnd (by simpa using h.color)
  refine ⟨⟨.pair (u.adj_step i) (h.color.trans h'.color.symm) atU.1 atV.1, ?_⟩, ?_⟩ <;> rintro _ (rfl | rfl)
  exacts [atU.2, atV.2, h.color, h'.color]

/-- The patterns for a star give a free star. -/
theorem free_star (h : (starCenter c).Matches col u i) (h' : (starEnd c).Matches col (u.step i) i) :
    col ∈ freeOfColor c (starAt u) := by
  have ends (j) : (starEnd c).Matches col (u.step j) j := by
    rcases letters i j with rfl | rfl | rfl
    exacts [h', h.2.1, h.2.2]
  have above (j) : col ((u.step j).step j) = c := by simpa using h.color
  have center : IsCenter col u := fun v adj => by
    obtain ⟨j, rfl⟩ := adj_iff_step.1 adj
    exact ⟨(ends j).color.trans h.color.symm, by cases c <;> exact Matches.isBoundary (ends j) (above j)⟩
  have color (v) (hv : v ∈ starAt u) : col v = c := ((IsCluster.star center).same_color hv (.inl rfl)).trans h.color
  refine ⟨⟨.star center, fun v hv givesWay => ?_⟩, color⟩
  have ⟨w, adj, differ, reason⟩ := givesWay
  cases c
  · rw [color v hv] at reason
    exact reason.2 ⟨u, center, hv⟩
  · rcases hv with rfl | outer
    · exact differ (center w adj).1
    · obtain ⟨j, rfl⟩ := adj_iff_step.1 outer
      exact (Matches.of_pairEnd (ends j) (above j)).2 givesWay

end Pattern

end Bisection
