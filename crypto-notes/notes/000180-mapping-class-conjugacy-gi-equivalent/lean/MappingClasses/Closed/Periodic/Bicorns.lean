import MappingClasses.Closed.Periodic.Sliding
import MappingClasses.Closed.Words.Minimal
import MappingClasses.Arcs.Surgery

/-!
# From one crossing to the next

This is the construction in Step 1 of Lemma 8.14. Let two arcs close up to curves that cross at the puncture. The first
crossing of the arcs is the next crossing of the curves. Following the first arc up to there, and the second back in
either direction, we get two simple arcs, the *unicorns*. They close up to the two *bicorn* curves, which consist of one
segment of each curve, and pushing along either of them takes the one crossing to the next.

By repeating this we can list the crossings in order, and see when we have gone once around.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Lines

variable {T : Triangulation} [T.IsClosed] {u v w x y z : T.Circle}

/-- Two walls of one curve that follow `x` are equal or nested. -/
theorem nested_total (h : z ∈ y.walls) (hy : y.Follows x) (hz : z.Follows x) : z.Nested y ∨ z = y ∨ y.Nested z := by
  by_picture [hy, hz, Circle.not_transverse_of_mem_walls h, ends z y]

theorem nested_of_ccw (h : z ∈ y.walls) (hy : y.Follows x) (hz : z.Follows x) (ccw : Ccw x z y) : z.Nested y := by
  by_picture [hy, ccw, hz, nested_total h hy hz]

theorem mem_walls_of_mem (hy : y ∈ x.walls) (hz : z ∈ x.walls) : z ∈ y.walls := Circle.walls_eq hy ▸ hz

/-- After `y`, the next wall of the same curve that crosses `x` is `z`. -/
structure IsNextCrossing (x y z : T.Circle) : Prop where
  mem : z ∈ y.walls
  follows : z.Follows x
  nested : z.Nested y
  first : ∀ w ∈ y.walls, w.Follows x → w.Nested y → ¬ z.Nested w

/-- `u` and `v` run along `x` from `y` to `z`, and return along the two segments of the other curve. They arrive at the
consecutive translates `w` and `slide z 1 w` of the wall `x`. -/
structure AreBicorns (x y z u v : T.Circle) : Prop where
  push_eq : u.push y = z ∨ u.push y = z.rev
  other : v.push = z.push * u.push
  arrive : ∃ w, (u.push x = w ∨ u.push x = w.rev) ∧ w.Follows z ∧ x.rev.Nested w ∧ (slide z 1 w).Nested x.rev

private theorem wall_of_mem_cuts (h : y.Follows x) {c : Chord} (hc : c ∈ x.cuts y) :
    T.wall c ∈ y.walls ∧ (T.wall c).Follows x ∧ (T.wall c).Nested y ∧ (slide x 1 y).Nested (T.wall c) := by
  obtain ⟨⟨mem, follows⟩, between⟩ := (Circle.bijOn_wall ⟨y.self_mem_walls, h⟩).mapsTo hc
  have order : Ccw x (T.wall c) y ∧ Ccw x (x.push y) (T.wall c) := by by_picture [Circle.ccw_push h.1, between]
  exact ⟨mem, follows, nested_of_ccw mem h follows order.1,
    nested_of_ccw (mem_walls_of_mem mem (slide_mem_walls x 1 y.self_mem_walls)) follows (slide_follows 1 h)
      (by simpa [slide] using order.2)⟩

private theorem exists_mem_cuts (h : y.Follows x) (mem : w ∈ y.walls) (follows : w.Follows x) (lower : w.Nested y)
    (upper : (slide x 1 y).Nested w) : ∃ c ∈ x.cuts y, T.wall c = w :=
  (Circle.bijOn_wall ⟨y.self_mem_walls, h⟩).surjOn
    ⟨⟨mem, follows⟩, by simpa [slide] using show Ccw (slide x 1 y) w y by by_picture [upper, lower]⟩

/-- If the two arcs do not cross, then the curves cross once. -/
theorem isNextCrossing_of_misses (h : y.Follows x) (misses : Misses (T.arcs {y.chord}) ⊤ x.1) :
    IsNextCrossing x y (slide x 1 y) :=
  ⟨slide_mem_walls x 1 y.self_mem_walls, slide_follows 1 h, by simpa using slide_nested h one_pos,
    fun _ mem follows lower upper =>
      let ⟨c, ⟨hc, cuts⟩, _⟩ := exists_mem_cuts h mem follows lower upper
      misses (u := c.1) (v := c.2) hc (by by_picture [cuts])⟩

section
variable {b c : Cusp} (h : y.Follows x) (first : IsFirstCrossed (T.arcs {y.chord}) ⊤ x.1 b c)
include first

omit [T.IsClosed] in
private theorem first_mem_cuts : (b, c) ∈ x.cuts y := ⟨first.mem, by by_picture [first.right, first.left]⟩

omit [T.IsClosed] in
/-- The two unicorns are simple arcs. -/
theorem isArc_unicorns : T.IsArc (⊤, b) ∧ T.IsArc (⊤, c) :=
  have all := y.isArc.isArcSystem.lifted.insert_unicorns x.isArc first
  ⟨all.isArc (.inl rfl), all.isArc (.inr (.inl rfl))⟩

include h

/-- The first lift of the arc `y` that the arc `x` crosses lies on the next wall. -/
theorem isNextCrossing_wall : IsNextCrossing x y (T.wall (b, c)) := by
  have cut := first_mem_cuts first
  obtain ⟨mem, follows, lower, upper⟩ := wall_of_mem_cuts h cut
  refine ⟨mem, follows, lower, fun w mem follows lower between => ?_⟩
  obtain ⟨⟨p, q⟩, hd, rfl⟩ := exists_mem_cuts h mem follows lower (nested_trans upper between)
  refine nested_irrefl _ (nested_trans between (Circle.nested_wall ⟨y.self_mem_walls, h⟩ hd cut ?_ ?_))
  · exact fun eq => nested_irrefl _ (eq ▸ between)
  · have cuts : Ccw ⊤ p x.1 ∧ Ccw x.1 q ⊤ := by have := hd.2; dsimp only at this; by_picture [this]
    show Beyond p q b c
    by_picture [first.right, first.left, cuts, first.misses_right hd.1, first.misses_left hd.1]

/-- The unicorns close up to the bicorn curves. -/
theorem areBicorns_wall : AreBicorns x y (T.wall (b, c)) (T.point (⊤, b)) (T.point (⊤, c)) := by
  have arc : T.IsArc (b, c) := y.isArc.isArcSystem.lifted.isArcSystem.isArc first.mem
  obtain ⟨δ, hδ, same⟩ := sameArc_iff.1 arc.sameArc_point.symm
  have start : δ ⊤ = b := congrArg Prod.fst same
  have stop : δ (T.point (b, c)).1 = c := congrArg Prod.snd same
  have push : (T.point (⊤, b)).push = T.push δ := by rw [← wall_top]; exact (isArc_unicorns first).1.push_wall hδ start
  have wall : T.wall (b, c) = T.push δ (T.point (b, c)) := by
    conv_lhs => rw [← same, wall_deck_smul hδ, wall_chord]
  have mod := pi_le_mod (push_mem_pi hδ)
  have which : T.point (b, c) = y ∨ T.point (b, c) = y.rev := by
    obtain ⟨_, rfl, same | same⟩ := first.mem
    exacts [.inl (by simp [← same.point_eq]), .inr (by simp [← same.point_eq, y.isArc.point_swap])]
  generalize T.point (b, c) = t at stop wall which
  refine ⟨?_, ?_, ?_⟩
  · rcases which with rfl | rfl <;> simp [push, wall, Circle.rev_apply mod]
  · rw [← wall_top c, (isArc_unicorns first).2.push_wall (mul_mem hδ (T.position_mem t.1)) (by simpa using stop),
      push, wall, Circle.push_apply mod, inv_mul_cancel_right, push_mul hδ (T.position_mem _)]
    rfl
  obtain ⟨s, hs, follows⟩ : ∃ s, (s = x ∨ s = x.rev) ∧ s.Follows t := by
    rcases which with rfl | rfl
    exacts [⟨_, .inr rfl, rev_follows.2 h⟩, ⟨x, .inl rfl, by by_picture [back y, h]⟩]
  -- Seen from the start of the other arc, the arc `x` is one of the crossings in the first period.
  have cut : δ⁻¹ • x.chord.swap ∈ t.cuts s := by
    refine ⟨(sameArc_smul (inv_mem hδ) _).mem_arcs ?_, ?_⟩
    · rcases hs with rfl | rfl
      exacts [swap_mem_arcs (subset_arcs rfl), x.isArc.swap.sameArc_point.symm.mem_arcs (subset_arcs rfl)]
    · rw [← ccw_apply_iff hδ, ← ccw_apply_iff (y := t.1) hδ, start, stop]
      simpa [Circle.chord, smul_chord] using show Ccw b x.1 c ∧ Ccw b c ⊤ by by_picture [first.right, first.left]
  obtain ⟨-, -, lower, upper⟩ := wall_of_mem_cuts follows cut
  rw [wall_deck_smul (inv_mem hδ), x.isArc.wall_swap, wall_chord, push_inv hδ,
    ← Circle.nested_apply_iff mod] at lower upper
  rw [push, wall]
  exact ⟨T.push δ s, by rcases hs with rfl | rfl <;> simp [Circle.rev_apply mod], (follows_map mod).2 follows,
    by simpa using lower, by simpa [slide_map mod] using upper⟩

end

/-! ## Going once around -/

section
variable {Y : ℕ → T.Circle} (start : (Y 0).Follows x) (next : ∀ k, IsNextCrossing x (Y k) (Y (k + 1)))
include next

theorem crossing_mem_walls : ∀ k, Y k ∈ (Y 0).walls
  | 0 => Circle.self_mem_walls _
  | k + 1 => Circle.walls_eq (crossing_mem_walls k) ▸ (next k).mem

omit [T.IsClosed] in
theorem crossing_nested {i j : ℕ} (lt : i < j) : (Y j).Nested (Y i) := by
  induction j, lt using Nat.le_induction with
  | base => exact (next i).nested
  | succ j _ ih => exact nested_trans (next j).nested ih

include start

omit [T.IsClosed] in
theorem crossing_follows : ∀ k, (Y k).Follows x
  | 0 => start
  | k + 1 => (next k).follows

/-- Once a full period has passed, every crossing has been seen. -/
theorem exists_slide_eq_crossing {i j : ℕ} (period : ¬ (slide x 1 (Y i)).Nested (Y j)) (mem : w ∈ (Y 0).walls)
    (follows : w.Follows x) : ∃ m, ∃ k < j, slide x m w = Y k := by
  have F := crossing_follows start next
  have M := crossing_mem_walls next
  obtain ⟨m, upper, lower⟩ := exists_slide_between (F i).1 follows.1
  have upper : Ccw x (slide x 1 (Y i)) (slide x (-m) w) := by simpa using ccw_slide x (-m) upper
  have lower : ¬ Ccw x (Y i) (slide x (-m) w) := fun h => lower (by simpa using ccw_slide x m h)
  have mem := slide_mem_walls x (-m) mem
  have follows := slide_follows (-m) follows
  refine ⟨-m, ?_⟩
  generalize slide x (-m) w = w at upper lower mem follows
  by_contra! none
  have grows : (slide x 1 (Y i)).Nested (Y i) := by simpa using slide_nested (F i) one_pos
  have le : i ≤ j := not_lt.1 fun lt => period (nested_trans grows (crossing_nested next lt))
  have behind : ¬ (Y j).Nested w := by
    clear period
    induction j, le using Nat.le_induction with
    | base => by_picture [F i, follows, lower]
    | succ j _ ih =>
      exact (next j).first w (mem_walls_of_mem (M j) mem) follows
        ((nested_total (mem_walls_of_mem (M j) mem) (F j) follows).resolve_right
          (not_or.2 ⟨none j (by omega), ih fun k lt => none k (by omega)⟩))
  have lies := nested_of_ccw (mem_walls_of_mem mem (slide_mem_walls x 1 (M i))) follows (slide_follows 1 (F i)) upper
  rcases nested_total (mem_walls_of_mem (M j) mem) (F j) follows with h | h | h
  exacts [period (nested_trans lies h), period (h ▸ lies), behind h]

/-- The curves cross at most `n` times exactly when a period passes within the first `n` crossings. -/
theorem crossesAtMost_iff {n : ℕ} : x.CrossesAtMost (Y 0) n ↔ ∃ i, ∃ j ≤ n, ¬ (slide x 1 (Y i)).Nested (Y j) := by
  have F := crossing_follows start next
  refine ⟨fun ⟨L, short, listed⟩ => ?_, fun ⟨i, j, le, period⟩ =>
    ⟨(List.range j).map Y, by simpa, fun w mem follows => ?_⟩⟩
  · choose m hm using fun k => listed _ (crossing_mem_walls next k) (F k)
    have key {i j : ℕ} (lt : i < j) (same : slide x (m i) (Y i) = slide x (m j) (Y j)) :
        ¬ (slide x 1 (Y i)).Nested (Y j) := by
      have eq : slide x (-m j + m i) (Y i) = Y j := by simpa using congrArg (slide x (-m j)) same
      have order {a b : ℤ} (h : (slide x a (Y i)).Nested (slide x b (Y i))) : b < a := by
        rcases lt_trichotomy b a with lt | rfl | lt
        exacts [lt, (nested_irrefl _ h).elim, (nested_irrefl _ (nested_trans h (slide_nested (F i) lt))).elim]
      have := order (a := -m j + m i) (b := 0) (by simpa [eq] using crossing_nested next lt)
      exact fun h => absurd (order (eq ▸ h)) (by omega)
    obtain ⟨i, hi, j, hj, ne, same⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := .range (n + 1))
      (t := L.toFinset) (f := fun k => slide x (m k) (Y k))
      (by simpa [Nat.lt_succ_iff] using L.toFinset_card_le.trans short)
      fun k _ => List.mem_toFinset.2 (hm k)
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne ne with lt | lt
    exacts [⟨i, j, by omega, key lt same⟩, ⟨j, i, by omega, key lt same.symm⟩]
  · obtain ⟨m, k, lt, eq⟩ := exists_slide_eq_crossing start next period mem follows
    exact ⟨m, List.mem_map.2 ⟨k, List.mem_range.2 lt, eq.symm⟩⟩

end

end Lines

end MappingClasses
