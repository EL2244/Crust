import MappingClasses.Frames.Combing

/-!
# Numbering the segments of an edge

Number the walls that cross an edge, in order. The segments of the edge lie between consecutive walls. There may be
exponentially many, but we need only those whose two walls part in the next triangle, so that its third corner can be
seen between them. These are consecutive, and are separated only by walls that end at that corner (`ends_at`).
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Combing.Walls

/-- On the way from `x` to `y` one crosses the walls `s 1, …, s n`. We put the two cusps before and after them. -/
structure Enumerates (W : Walls) (x y : Cusp) (n : ℕ) (s : ℕ → Chord) : Prop where
  farey : Farey x y
  first : s 0 = (x, x)
  last : s (n + 1) = (y, y)
  mem : ∀ k < n, s (k + 1) ∈ W.set
  across : ∀ k < n, Ccw x (s (k + 1)).1 y ∧ Ccw y (s (k + 1)).2 x
  sorted : ∀ j < n, ∀ i < j, Ccw x (s (i + 1)).1 (s (j + 1)).1 ∨ Ccw (s (j + 1)).2 (s (i + 1)).2 x
  complete : ∀ w ∈ W.set, Ccw x w.1 y ∧ Ccw y w.2 x → ∃ k < n, s (k + 1) = w

namespace Enumerates

variable {W : Walls} {x y z : Cusp} {n i j k : ℕ} {s : ℕ → Chord} {u v : Chord} (h : W.Enumerates x y n s)
include h

theorem mem_set (le : k ≤ n + 1) : s k ∈ W.set := by
  obtain _ | k := k
  · exact h.first ▸ W.self_mem x
  obtain rfl | lt := (Nat.le_of_succ_le_succ le).eq_or_lt
  exacts [h.last ▸ W.self_mem y, h.mem k lt]

theorem hides_start (le : k ≤ n) : Hides ((s k).2, (s k).1) x := by
  obtain _ | k := k
  · exact h.first ▸ hides_self x
  · by_picture [h.across k le]

theorem hides_finish (le : k ≤ n) : Hides (s (k + 1)) y := by
  obtain rfl | lt := le.eq_or_lt
  · exact h.last ▸ hides_self y
  · by_picture [h.across k lt]

/-- Any two of the walls are distinct, and hide disjoint intervals when they are turned towards each other. -/
theorem separate (lt : i < j) (le : j ≤ n + 1) :
    Separate ((s i).2, (s i).1) (s j) ∧ ¬ ((s i).1 = (s j).1 ∧ (s i).2 = (s j).2) := by
  obtain _ | j := j
  · omega
  obtain _ | i := i <;> obtain rfl | hj := (Nat.le_of_succ_le_succ le).eq_or_lt
  · rw [h.first, h.last]
    by_picture [h.farey.ne]
  · rw [h.first]
    by_picture [h.across j hj]
  · rw [h.last]
    by_picture [h.across i (Nat.lt_of_succ_lt_succ lt)]
  · have hi : i < n := by omega
    by_picture [h.across i hi, h.across j hj, W.not_linked (h.mem i hi) (h.mem j hj),
      h.sorted j hj i (Nat.lt_of_succ_lt_succ lt)]

/-- Consecutive walls cut out a segment. -/
theorem segment (le : k ≤ n) : W.Segment x y ((s k).2, (s k).1) (s (k + 1)) := by
  refine ⟨⟨W.swap_mem (h.mem_set (by omega)), h.mem_set (by omega), (h.separate (by omega) (by omega)).1,
    fun (a, b) hw before after => ?_⟩, h.farey, h.hides_start le, h.hides_finish le⟩
  have across : Ccw x b y ∧ Ccw y a x := by
    by_picture [h.farey.ne, before.hides (h.hides_start le), after.hides (h.hides_finish le)]
  obtain ⟨j, lt, eq⟩ := h.complete _ (W.swap_mem hw) across
  have ne : a ≠ b := by by_picture [across]
  obtain early | rfl | rfl | late : j + 1 < k ∨ j + 1 = k ∨ j = k ∨ k + 1 < j + 1 := by omega
  · have := eq ▸ h.separate early (by omega)
    exact False.elim (by by_picture [ne, before, this])
  · exact .inl (by rw [eq])
  · exact .inr eq.symm
  · have := eq ▸ h.separate late (by omega)
    exact False.elim (by by_picture [ne, after, this])

/-- There are no other segments, except degenerate ones that slide onto walls. -/
theorem exists_index (segment : W.Segment x y u v) (new : (W.home u, W.home v) ∉ W.set) :
    ∃ k ≤ n, s k = (u.2, u.1) ∧ s (k + 1) = v := by
  obtain ⟨i, hi, hu⟩ : ∃ i ≤ n, s i = (u.2, u.1) := by
    obtain cusp | across : u.2 = x ∧ u.1 = x ∨ Ccw x u.2 y ∧ Ccw y u.1 x := by
      by_picture [segment.start, segment.not_hasEnd new, segment.finish, segment.separate]
    · exact ⟨0, n.zero_le, by rw [h.first, cusp.1, cusp.2]⟩
    · obtain ⟨k, lt, eq⟩ := h.complete _ (W.swap_mem segment.left) across
      exact ⟨k + 1, lt, eq⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j ≤ n, s (j + 1) = v := by
    obtain cusp | across : y = v.1 ∧ y = v.2 ∨ Ccw x v.1 y ∧ Ccw y v.2 x := by
      by_picture [segment.finish, segment.symm.not_hasEnd (mt W.swap_mem new), segment.start, segment.separate]
    · exact ⟨n, le_rfl, h.last.trans (Prod.ext cusp.1 cusp.2)⟩
    · exact (h.complete _ segment.right across).imp fun _ => .imp_left le_of_lt
  obtain rfl : u = ((s i).2, (s i).1) := by rw [hu]
  obtain far | rfl | rfl | reversed : i < j ∨ i = j ∨ i = j + 1 ∨ j + 1 < i := by omega
  · have before := h.separate (Nat.lt_add_one i) (by omega)
    have after := h.separate (Nat.add_lt_add_right far 1) (by omega)
    have across := h.across i (far.trans_le hj)
    have := segment.empty _ (W.swap_mem (h.mem i (by omega))) (by by_picture [across, h.hides_start hi, before])
      (by by_picture [across, h.hides_finish hj, after])
    simp only [Prod.ext_iff] at this
    exact (this.elim (fun eq => before.2 ⟨eq.2.symm, eq.1.symm⟩) after.2).elim
  · exact ⟨i, hi, rfl, rfl⟩
  · exact absurd (W.home_swap segment.right ▸ W.self_mem _) new
  · have lt : j < n := by omega
    exfalso
    by_picture [h.separate reversed (Nat.le_succ_of_le hi), segment.separate, h.hides_start hi, h.across j lt]

/-- Let `s i` be the last wall that does not hide `z`. If `z` can be seen from the `k`-th segment, then the walls from
there up to `s i` all end at `z`. -/
theorem ends_at (ahead : Ccw x y z) (hi : i ≤ n ∧ ¬ Hides ((s i).2, (s i).1) z)
    (next : ¬ (i + 1 ≤ n ∧ ¬ Hides ((s (i + 1)).2, (s (i + 1)).1) z)) (hk : k ≤ n)
    (before : ¬ Hides ((s k).2, (s k).1) z) (after : ¬ Hides (s (k + 1)) z) :
    k ≤ i ∧ ∀ j, k ≤ j → j < i → (s (j + 1)).2 = z := by
  have mono {i j : ℕ} (le : i ≤ j) (lt : j < n) : ¬ Ccw y (s (i + 1)).2 (s (j + 1)).2 := by
    obtain rfl | ij := le.eq_or_lt
    · exact not_ccw_self_right
    have hi := ij.trans lt
    by_picture [h.across i hi, h.across j lt, W.not_linked (h.mem i hi) (h.mem j lt), h.sorted j lt i ij]
  have back {j : ℕ} (lt : j < n) : Hides ((s (j + 1)).2, (s (j + 1)).1) z ↔ Ccw y (s (j + 1)).2 z := by
    by_picture [ahead, h.across j lt]
  refine ⟨not_lt.1 fun lt => next ⟨by omega, ?_⟩, fun j kj ji => ?_⟩
  · obtain _ | k := k
    · omega
    rw [back hk] at before
    rw [back (by omega)]
    by_picture [(h.across k hk).2.ne₁₂, before, mono (Nat.le_of_lt_succ lt) hk]
  · obtain _ | i := i
    · omega
    have lt : j < n := by omega
    have front : ¬ Ccw y z (s (k + 1)).2 := by by_picture [ahead, h.across k (kj.trans_lt lt), after]
    by_picture [ahead.ne₂₃, (h.across j lt).2.ne₁₂, (h.across k (kj.trans_lt lt)).2.ne₁₂, front, mono kj lt,
      (h.across i hi.1).2.ne₁₂, mt (back hi.1).2 hi.2, mono (Nat.le_of_lt_succ ji) hi.1]

end Enumerates

end Combing.Walls

end MappingClasses
