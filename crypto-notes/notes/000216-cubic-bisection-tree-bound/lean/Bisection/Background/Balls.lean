import Bisection.Background.Tree

/-! # Balls in the cubic tree

In each of the three directions from a vertex there are `2 ^ k` vertices at distance `k + 1`. -/

open Finset

namespace Bisection.Vertex

variable {v w : Vertex} {r k : ℕ} {j : Fin 3}

/-- The vertices within distance `r` of `v`. -/
def ball (v : Vertex) : (r : ℕ) → Finset Vertex
  | 0 => {v}
  | r + 1 => insert v (univ.biUnion fun i => (v.step i).ball r)

@[simp] theorem mem_ball : w ∈ v.ball r ↔ tree.dist v w ≤ r := by
  induction r generalizing v with
  | zero => rw [ball, mem_singleton, Nat.le_zero, dist_eq_zero, eq_comm]
  | succ r ih =>
    simp only [ball, mem_insert, mem_biUnion, mem_univ, true_and, ih]
    constructor
    · rintro (rfl | ⟨i, near⟩)
      · simp
      · exact (dist_le_step_dist v w i).trans (Nat.succ_le_succ near)
    · refine fun near => or_iff_not_imp_left.2 fun ne => ?_
      obtain ⟨i, closer, -⟩ := exists_step_towards (Ne.symm ne)
      exact ⟨i, by omega⟩

/-- The vertices at distance `k + 1` from `v` in the direction `j`. -/
noncomputable def level (v : Vertex) (j : Fin 3) (k : ℕ) : Finset Vertex :=
  {w ∈ (v.step j).ball k | tree.dist v w = k + 1}

theorem mem_level : w ∈ v.level j k ↔ tree.dist v w = k + 1 ∧ tree.dist (v.step j) w = k := by
  have := dist_le_step_dist v w j
  rw [level, mem_filter, mem_ball]
  omega

theorem exists_mem_level (h : tree.dist v w = k + 1) : ∃ j, w ∈ v.level j k := by
  obtain ⟨j, closer, -⟩ := exists_step_towards (v := v) (w := w) (mt dist_eq_zero.2 (by omega))
  exact ⟨j, mem_level.2 (by omega)⟩

/-- A vertex in the direction `j` comes closer with the step `j`, and recedes with the other two. -/
theorem step_dist_of_mem_level (h : w ∈ v.level j k) (i : Fin 3) :
    tree.dist (v.step i) w = if i = j then k else k + 2 := by
  rw [mem_level] at h
  obtain ⟨j', -, farther⟩ := exists_step_towards (v := v) (w := w) (mt dist_eq_zero.2 (by omega))
  have := farther i
  have := farther j
  grind

theorem disjoint_level (v : Vertex) (k : ℕ) (s : Set (Fin 3)) : s.PairwiseDisjoint (v.level · k) :=
  fun i _ j _ ne => disjoint_left.2 fun w hi hj => by
    simpa [ne, (mem_level.1 hi).2] using step_dist_of_mem_level hj i

/-- The levels double in size, since each consists of two levels of the next vertex. -/
theorem card_level (v : Vertex) (j : Fin 3) (k : ℕ) : #(v.level j k) = 2 ^ k := by
  induction k generalizing v j with
  | zero => simp [level, ball, filter_singleton]
  | succ k ih =>
    have split : v.level j (k + 1) = (univ.erase j).biUnion ((v.step j).level · k) := by
      ext w
      have back (i) (h : w ∈ (v.step j).level i k) : tree.dist v w = if j = i then k else k + 2 := by
        simpa using step_dist_of_mem_level h j
      simp only [mem_biUnion, mem_erase, mem_univ, and_true]
      rw [mem_level]
      constructor
      · rintro ⟨far, near⟩
        obtain ⟨i, h⟩ := exists_mem_level near
        exact ⟨i, by have := back i h; grind, h⟩
      · rintro ⟨i, ne, h⟩
        exact ⟨by rw [back i h, ite_eq_right ne.symm], (mem_level.1 h).1⟩
    rw [split, card_biUnion (disjoint_level _ k _)]
    simp [ih, pow_succ']

/-- A ball consists of its center and the levels in the three directions. -/
theorem sum_ball {M : Type} [AddCommMonoid M] (f : Vertex → M) (v : Vertex) (r : ℕ) :
    ∑ w ∈ v.ball r, f w = f v + ∑ k ∈ range r, ∑ j, ∑ w ∈ v.level j k, f w := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    have sphere : v.ball (r + 1) \ v.ball r = univ.biUnion (v.level · r) := by
      ext w
      simp only [mem_sdiff, mem_ball, mem_biUnion, mem_univ, true_and]
      exact ⟨fun h => exists_mem_level (by omega), fun ⟨j, h⟩ => by have := mem_level.1 h; omega⟩
    have inside : v.ball r ⊆ v.ball (r + 1) := fun w h => mem_ball.2 (Nat.le_succ_of_le (mem_ball.1 h))
    rw [← sum_sdiff inside, ih, sphere, sum_biUnion (disjoint_level v r _), sum_range_succ, add_comm, add_assoc]

/-- A ball of radius `r` has `3 · 2 ^ r - 2` vertices. -/
theorem card_ball (v : Vertex) (r : ℕ) : #(v.ball r) + 2 = 3 * 2 ^ r := by
  rw [card_eq_sum_ones, sum_ball]
  simp only [← card_eq_sum_ones, card_level, Fin.sum_univ_three]
  induction r with
  | zero => rfl
  | succ r ih => rw [sum_range_succ]; omega

theorem card_ball_le (v : Vertex) (r : ℕ) : #(v.ball r) ≤ 3 * 2 ^ r := Nat.le.intro (card_ball v r)

theorem eq_or_step_of_dist_le_one (near : tree.dist v w ≤ 1) : w = v ∨ ∃ i, w = v.step i := by
  simpa [ball] using mem_ball.2 near

@[simp] theorem step_dist_step (v : Vertex) (i j : Fin 3) : tree.dist (v.step i) (v.step j) = if i = j then 0 else 2 :=
  step_dist_of_mem_level (k := 0) (by simp [mem_level]) i

/-- From `v` and its neighbors, the way to a vertex in the direction `j` leads through `v.step j`. -/
theorem dist_of_mem_level {u : Vertex} (near : tree.dist v u ≤ 1) (h : w ∈ v.level j k) :
    tree.dist u w = k + tree.dist u (v.step j) := by
  obtain rfl | ⟨i, rfl⟩ := eq_or_step_of_dist_le_one near
  · rw [(mem_level.1 h).1, dist_step]
  · rw [step_dist_of_mem_level h, step_dist_step]
    split <;> rfl

end Bisection.Vertex
