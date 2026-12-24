import MappingClasses.Definitions

/-!
# Gluing the sides of a polygon

An ideal polygon whose sides are glued in pairs is a surface. We triangulate it by the *fan* of diagonals from its
vertex `0`. The triangle `j` has the vertices `0`, `j + 1`, `j + 2`, and its sides are the oriented edges `3 j`,
`3 j + 1`, `3 j + 2`.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- A polygon with `n` sides. The side `i` begins at the vertex `i`, and is glued to the side `opp i`. -/
structure Fan where
  n : ℕ
  opp : ℕ → ℕ
  two_lt : 2 < n
  opp_lt : ∀ i < n, opp i < n
  opp_opp : ∀ i < n, opp (opp i) = i
  opp_ne : ∀ i < n, opp i ≠ i

namespace Fan

variable (F : Fan) {i e : ℕ}

/-- The vertex at which an edge begins. -/
def vertex (e : ℕ) : ℕ := if e % 3 = 0 then 0 else e / 3 + e % 3

/-- The edge that runs along a side. -/
def side (i : ℕ) : ℕ := min (3 * i - 2) (3 * F.n - 7)

/-- The edge is a side of the polygon, and not a diagonal. -/
abbrev IsSide (e : ℕ) : Prop := F.side (vertex e) = e

/-- The next side of a triangle. -/
def next (e : ℕ) : ℕ := if e % 3 = 2 then e - 2 else e + 1

/-- The same edge in the other direction. -/
def rev (e : ℕ) : ℕ := if F.IsSide e then F.side (F.opp (vertex e)) else if e % 3 = 2 then e + 1 else e - 1

/-- The vertex that is glued to the vertex `i` along the side `i`. -/
def glued (i : ℕ) : ℕ := if F.opp i + 1 = F.n then 0 else F.opp i + 1

theorem side_lt (i : ℕ) : F.side i < 3 * (F.n - 2) := by grind [side, F.two_lt]

theorem vertex_lt (he : e < 3 * (F.n - 2)) : vertex e < F.n := by grind [vertex]

theorem vertex_side (hi : i < F.n) : vertex (F.side i) = i := by
  have := F.two_lt
  unfold vertex side
  split <;> omega

theorem isSide_side (hi : i < F.n) : F.IsSide (F.side i) := by rw [IsSide, F.vertex_side hi]

theorem isSide_iff (he : e < 3 * (F.n - 2)) : F.IsSide e ↔ e = 0 ∨ e % 3 = 1 ∨ e + 1 = 3 * (F.n - 2) := by
  unfold IsSide vertex side
  split <;> omega

theorem rev_side (hi : i < F.n) : F.rev (F.side i) = F.side (F.opp i) := by
  rw [rev, ite_eq_left (F.isSide_side hi), F.vertex_side hi]

theorem rev_diagonal {j : ℕ} (hj : j + 3 < F.n) : F.rev (3 * j + 2) = 3 * j + 3 ∧ F.rev (3 * j + 3) = 3 * j + 2 := by
  have := F.isSide_iff (e := 3 * j + 2) (by omega)
  have := F.isSide_iff (e := 3 * j + 3) (by omega)
  unfold rev
  constructor <;> split_ifs <;> omega

/-- An edge is a side or a diagonal. -/
theorem edge_cases (he : e < 3 * (F.n - 2)) :
    (∃ i < F.n, e = F.side i) ∨ ∃ j, j + 3 < F.n ∧ (e = 3 * j + 2 ∨ e = 3 * j + 3) := by
  by_cases h : F.IsSide e
  · exact .inl ⟨_, F.vertex_lt he, h.symm⟩
  · rw [F.isSide_iff he] at h
    exact .inr ⟨(e - 2) / 3, by omega⟩

theorem rev_spec (he : e < 3 * (F.n - 2)) : F.rev e < 3 * (F.n - 2) ∧ F.rev (F.rev e) = e ∧ F.rev e ≠ e := by
  obtain ⟨i, hi, rfl⟩ | ⟨j, hj, rfl | rfl⟩ := F.edge_cases he
  · have hi' := F.opp_lt i hi
    rw [F.rev_side hi, F.rev_side hi', F.opp_opp i hi]
    exact ⟨F.side_lt _, rfl, fun h => F.opp_ne i hi (by rw [← F.vertex_side hi', h, F.vertex_side hi])⟩
  all_goals
    simp only [(F.rev_diagonal hj).1, (F.rev_diagonal hj).2, true_and]
    omega

theorem next_spec (he : e < 3 * (F.n - 2)) : next e < 3 * (F.n - 2) ∧ next (next (next e)) = e ∧ next e ≠ e := by
  unfold next
  split_ifs <;> omega

/-- We get from each edge to the one with the next number without crossing a side. -/
theorem edge_step (he : e + 1 < 3 * (F.n - 2)) : e + 1 = next e ∨ e + 1 = F.rev e ∧ ¬ F.IsSide e := by
  have := F.isSide_iff (e := e) (by omega)
  unfold next rev
  split_ifs <;> omega

/-- `rev`, as a permutation of the edges. -/
def revPerm : Perm (Fin (3 * (F.n - 2))) where
  toFun e := ⟨F.rev e, (F.rev_spec e.2).1⟩
  invFun e := ⟨F.rev e, (F.rev_spec e.2).1⟩
  left_inv e := by simp only [(F.rev_spec e.2).2.1]
  right_inv e := by simp only [(F.rev_spec e.2).2.1]

/-- `next`, as a permutation of the edges. -/
def nextPerm : Perm (Fin (3 * (F.n - 2))) where
  toFun e := ⟨next e, (F.next_spec e.2).1⟩
  invFun e := ⟨next (next e), (F.next_spec (F.next_spec e.2).1).1⟩
  left_inv e := by simp only [(F.next_spec e.2).2.1]
  right_inv e := by simp only [(F.next_spec e.2).2.1]

/-- So every edge can be reached from the first without crossing a side. -/
theorem reach {r : Fin (3 * (F.n - 2)) → Fin (3 * (F.n - 2)) → Prop} (next : ∀ e, r e (F.nextPerm e))
    (rev : ∀ e, ¬ F.IsSide e.val → r e (F.revPerm e)) (e : Fin (3 * (F.n - 2))) :
    Relation.ReflTransGen r ⟨0, e.pos⟩ e := by
  obtain ⟨e, he⟩ := e
  induction e with
  | zero => exact .refl
  | succ e ih =>
    refine (ih (by omega)).tail ?_
    obtain h | ⟨h, diagonal⟩ := F.edge_step he
    · exact (Fin.ext h : ⟨e + 1, he⟩ = F.nextPerm ⟨e, by omega⟩) ▸ next _
    · exact (Fin.ext h : ⟨e + 1, he⟩ = F.revPerm ⟨e, by omega⟩) ▸ rev _ diagonal

/-- The surface, with its triangulation. -/
abbrev T : Triangulation where
  size := 3 * (F.n - 2)
  rev := F.revPerm
  next := F.nextPerm
  size_pos := by have := F.two_lt; omega
  rev_rev := F.revPerm.left_inv
  rev_ne e h := (F.rev_spec e.2).2.2 (congrArg Fin.val h)
  next_next_next := F.nextPerm.left_inv
  next_ne e h := (F.next_spec e.2).2.2 (congrArg Fin.val h)
  connected e e' := by
    refine .trans ?_ (F.reach (fun _ => .inr rfl) (fun _ _ => .inl rfl) e')
    have path := F.reach (r := fun a b => b = F.revPerm a ∨ b = F.nextPerm a) (fun _ => .inr rfl)
      (fun _ _ => .inl rfl) e
    generalize (⟨0, e.pos⟩ : Fin _) = base at path
    induction path with
    | refl => exact .refl
    | @tail a _ _ step ih =>
      obtain rfl | rfl := step
      exacts [ih.head (.inl (F.revPerm.left_inv a).symm), (ih.head (.inr (F.nextPerm.left_inv a).symm)).head (.inr rfl)]

/-- Turning about a puncture, we stay at one vertex of the polygon until we cross a side. -/
theorem vertex_next_rev (he : e < 3 * (F.n - 2)) :
    vertex (next (F.rev e)) = if F.IsSide e then F.glued (vertex e) else vertex e := by
  have := F.isSide_iff he
  have := F.opp_lt _ (F.vertex_lt he)
  by_cases h : F.IsSide e
  · rw [rev, ite_eq_left h, ite_eq_left h, glued]
    generalize F.opp (vertex e) = i at *
    unfold vertex next side
    split_ifs <;> omega
  · rw [rev, ite_eq_right h, ite_eq_right h]
    unfold vertex next
    split_ifs <;> omega

end Fan

end MappingClasses
