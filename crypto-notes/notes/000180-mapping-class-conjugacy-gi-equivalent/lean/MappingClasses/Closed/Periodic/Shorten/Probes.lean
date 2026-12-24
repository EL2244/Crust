import MappingClasses.Closed.Periodic.Border
import MappingClasses.Arcs.Crossings

/-!
# Short curves that fill the surface

The edges of the triangulation close up to curves, but these need not fill the closed surface, since none of them
crosses a separating one. Together with their flips they do. We call these arcs *probes*, and use them in place of the
paper's `e` and `y(e)`. The point is that their walls hang together: an interval of the circle that separates the two
ends of no probe contains all of them or none. We also show that two probes cross at most six times.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Lines

variable {T : Triangulation} {p q r s u v : Cusp} {b : Chord}

/-- The other diagonal of the quadrilateral around an edge. -/
def flipped (p q : Cusp) : Chord := (apex p q, apex q p)

theorem eq_of_linked_flipped (h : Farey p q) (e : Farey u v) (l : Linked (apex p q) (apex q p) u v) :
    u = p ∧ v = q ∨ u = q ∧ v = p := by
  by_picture [h.triangle.ccw, h.symm.triangle.ccw, l, h.triangle.rotate.farey.not_linked e,
    h.triangle.rotate.rotate.farey.not_linked e, h.symm.triangle.rotate.farey.not_linked e,
    h.symm.triangle.rotate.rotate.farey.not_linked e]

/-- A flipped edge crosses no edge but the original one. -/
theorem apart_flipped_or (h : Farey p q) (e : Farey u v) :
    T.Apart (flipped p q) (u, v) ∨ T.SameArc (u, v) (p, q) ∨ T.SameArc (u, v) (q, p) :=
  or_iff_not_imp_right.2 fun other γ hγ l => other <|
    (eq_of_linked_flipped h ((sameArc_smul hγ (u, v)).farey e) l).imp (⟨γ, hγ, ·⟩) (⟨γ, hγ, ·⟩)

variable [T.IsClosed] {U : Set T.Circle} {w x y z : T.Circle}

/-- An arc that enters a triangle leaves it, or ends in the opposite corner. -/
theorem arcInter_le_add (ccw : Ccw p q r) (turn : ¬ Ccw p (T.loop p q) r) (b : Chord) :
    T.arcInter (q, r) b ≤ T.arcInter (p, q) b + T.arcInter (p, r) b + 2 := by
  have ending (b : Chord) : ∃ z, ∀ s, T.SameArc b (p, s) → Ccw q s r → s = z := by
    have within {s : Cusp} (h : Ccw q s r) : T.WithinTurn p q s := by
      by_picture [ccw, h, T.ccw_loop ccw.ne₁₂.symm, turn]
    by_cases some : ∃ z, T.SameArc b (p, z) ∧ Ccw q z r
    · exact some.imp fun z hz s same h => (within h).eq_of_sameArc (within hz.2) (same.symm.trans hz.1)
    · exact ⟨p, fun s same h => (some ⟨s, same, h⟩).elim⟩
  obtain ⟨z, hz⟩ := ending b
  obtain ⟨z', hz'⟩ := ending b.swap
  simp only [arcInter_eq_ncard]
  refine (Set.ncard_le_ncard ?_ ((((T.finite_sameArc_linked b p q).union (T.finite_sameArc_linked b p r)).insert
    (p, z)).insert (z', p))).trans <| (Set.ncard_insert_le ..).trans <| Nat.succ_le_succ <|
      (Set.ncard_insert_le ..).trans <| Nat.succ_le_succ (Set.ncard_union_le ..)
  rintro ⟨u, v⟩ ⟨same, (l : Linked q r u v)⟩
  obtain ⟨rfl, h⟩ | ⟨rfl, h⟩ | h : v = p ∧ Ccw q u r ∨ u = p ∧ Ccw q v r ∨ Linked p q u v ∨ Linked p r u v := by
    by_picture [ccw, l]
  exacts [.inl (by rw [hz' u same.swap h]), .inr (.inl (by rw [hz v same h])),
    .inr (.inr (h.imp (⟨same, ·⟩) (⟨same, ·⟩)))]

/-- No two sides of a triangle are glued to each other. -/
theorem not_sameArc_sides (t : FareyTriangle p q r) : ¬ T.SameArc (p, q) (p, r) ∧ ¬ T.SameArc (p, q) (r, p) := by
  have arc : T.IsArc (p, q) := isArc_of_farey t.farey
  refine ⟨fun same => t.ccw.ne₂₃ (WithinTurn.eq_of_sameArc ⟨.inl rfl, T.ccw_loop t.ccw.ne₁₂.symm⟩ ?_ same),
    fun ⟨γ, hγ, h₁, h₂⟩ => ?_⟩
  · have h₁ : Ccw p q (T.previous (p, q)) := arc.ccw_previous
    have h₂ : Ccw p (T.previous (p, q)) (T.loop p q) := arc.ccw_previous_loop
    by_picture [t.ccw, h₁, h₂, t.rotate.farey.not_linked (x := T.previous (p, q)) (y := p)
      (arc.sameArc_previous.farey t.farey)]
  · refine T.next_ne (T.under r p) ((under_next t.rotate.rotate).symm.trans ?_)
    rw [← under_apply hγ]
    exact congrArg₂ _ h₁ h₂

/-- No edge begins inside a corner. -/
theorem not_ccw_corner (t : FareyTriangle p q r) (e : Farey u v) :
    ¬ Ccw (T.point (p, q)) (T.point (u, v)) (T.point (p, r)) := by
  obtain ⟨s, arc, eq, after, before⟩ := (T.point (u, v)).exists_lift t.ccw.ne₁₂.symm
  have edge : Farey p s := ((point_eq_point_iff (isArc_of_farey e) arc).1 eq.symm).farey e
  rw [← eq]
  obtain rfl | rfl | h : s = q ∨ s = r ∨ Ccw p r s := by by_picture [t.ccw, after, edge.not_linked t.rotate.farey]
  exacts [by simp, by simp,
    (ccw_point (isArc_of_farey t.farey) (isArc_of_farey t.rotate.rotate.farey.symm) arc t.ccw h before).asymm]

theorem isArc_flipped (h : Farey p q) : T.IsArc (flipped p q) := by
  have apart {p q : Cusp} (h : Farey p q) :
      T.Apart (p, apex p q) (flipped p q) ∧ T.Apart (q, apex p q) (flipped p q) := by
    have h₁ := not_sameArc_sides (T := T) h.triangle
    have h₂ := not_sameArc_sides (T := T) h.triangle.rotate
    exact ⟨((apart_flipped_or h h.triangle.rotate.rotate.farey.symm).resolve_right
      (·.elim (h₁.1 ·.symm) (h₁.2 ·.symm.swap))).symm,
      ((apart_flipped_or h h.triangle.rotate.farey).resolve_right (·.elim h₂.2 h₂.1)).symm⟩
  refine ⟨show apex p q ≠ apex q p by by_picture [h.triangle.ccw, h.symm.triangle.ccw], fun γ hγ l => ?_⟩
  have h₁ := And.intro ((apart h).1 γ hγ) ((apart h).2 γ hγ)
  have h₂ := And.intro ((apart h.symm).1 γ hγ) ((apart h.symm).2 γ hγ)
  have edge : Farey (γ (apex p q)) (γ (apex q p)) := by
    dsimp only [flipped] at h₁ h₂ l
    obtain ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩ : γ (apex p q) = p ∧ γ (apex q p) = q ∨ γ (apex p q) = q ∧ γ (apex q p) = p := by
      by_picture [h.triangle.ccw, h.symm.triangle.ccw, l, h₁, h₂]
    all_goals rw [k₁, k₂]
    exacts [h, h.symm]
  exact h.not_linked (x := apex p q) (y := apex q p) ((sameArc_smul hγ (flipped p q)).symm.farey edge)
    (by by_picture [h.triangle.ccw, h.symm.triangle.ccw])

/-- A flipped edge begins inside the corner opposite the edge. -/
theorem ccw_flipped (h : Farey p q) : Ccw (T.point (apex p q, p)) (T.point (flipped p q)) (T.point (apex p q, q)) := by
  have t := h.triangle.rotate.rotate
  have order : Ccw (apex p q) p (apex q p) ∧ Ccw (apex p q) (apex q p) q := by
    by_picture [h.triangle.ccw, h.symm.triangle.ccw]
  have same : T.SameArc (apex p q, p) (apex p q, T.loop (apex p q) p) := ⟨_, T.loop_mem _, T.loop_apply_self _, rfl⟩
  have ne : T.loop (apex p q) p ≠ q := fun eq => (not_sameArc_sides t).1 (by rwa [eq] at same)
  refine ccw_point (isArc_of_farey t.farey) (isArc_flipped h) (isArc_of_farey h.triangle.rotate.farey.symm) order.1
    order.2 ?_
  by_picture [t.ccw, T.ccw_loop t.ccw.ne₁₂.symm, ne,
    h.not_linked (x := apex p q) (y := T.loop (apex p q) p) (same.farey t.farey)]

/-- `y` is an edge or a flipped edge. -/
def IsProbe (y : T.Circle) : Prop := ∃ p q, Farey p q ∧ (y = T.point (p, q) ∨ y = T.point (flipped p q))

omit [T.IsClosed] in
theorem isProbe_edge (h : Farey p q) : IsProbe (T.point (p, q)) := ⟨p, q, h, .inl rfl⟩

omit [T.IsClosed] in
theorem isProbe_flipped (h : Farey p q) : IsProbe (T.point (flipped p q)) := ⟨p, q, h, .inr rfl⟩

theorem rev_edge (h : Farey p q) : (T.point (p, q)).rev = T.point (q, p) :=
  (isArc_of_farey (a := (p, q)) h).point_swap.symm

theorem rev_flipped (h : Farey p q) : (T.point (flipped p q)).rev = T.point (flipped q p) :=
  (isArc_flipped h).point_swap.symm

theorem IsProbe.rev (h : IsProbe y) : IsProbe y.rev := by
  obtain ⟨p, q, h, rfl | rfl⟩ := h
  exacts [rev_edge (T := T) h ▸ isProbe_edge h.symm, rev_flipped (T := T) h ▸ isProbe_flipped h.symm]

/-- A probe crosses at most one side of a triangle. -/
theorem IsProbe.apart_or (h : IsProbe y) (t : FareyTriangle p q r) :
    T.Apart y.chord (p, q) ∨ T.Apart y.chord (p, r) := by
  obtain ⟨u, v, h, rfl | rfl⟩ := h
  · exact .inl (apart_of_farey ((isArc_of_farey (a := (u, v)) h).sameArc_point.farey h) t.farey)
  have same := (isArc_flipped (T := T) h).sameArc_point
  have sides := not_sameArc_sides (T := T) t
  rcases apart_flipped_or (T := T) h t.farey with h₁ | h₁
  · exact .inl (h₁.congr same (.refl _))
  rcases apart_flipped_or (T := T) h t.rotate.rotate.farey.symm with h₂ | h₂
  · exact .inr (h₂.congr same (.refl _))
  exfalso
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  exacts [sides.1 (h₁.trans h₂.symm), sides.2 (h₁.trans h₂.swap.symm), sides.2 (h₁.trans h₂.swap.symm),
    sides.1 (h₁.trans h₂.symm)]

/-- A bound on the crossings with the edges gives one for the probes. -/
theorem IsProbe.arcInter_le_of_edges (h : IsProbe y) {n : ℕ} (edges : ∀ p q, Farey p q → T.arcInter (p, q) b ≤ n) :
    T.arcInter y.chord b ≤ n + n + 2 := by
  obtain ⟨p, q, h, rfl | rfl⟩ := h
  · rw [← arcInter_congr (isArc_of_farey (a := (p, q)) h).sameArc_point (.refl b)]
    exact (edges p q h).trans (by omega)
  rw [← arcInter_congr (isArc_flipped h).sameArc_point (.refl b)]
  have t := h.triangle.rotate
  have same : T.SameArc (q, apex p q) (q, T.loop q (apex p q)) := ⟨_, T.loop_mem _, T.loop_apply_self _, rfl⟩
  have edge : Farey q (T.loop q (apex p q)) := same.farey t.farey
  have ne : T.loop q (apex p q) ≠ p := fun eq => (not_sameArc_sides t).1 (by rwa [eq] at same)
  have turn : Ccw q (apex p q) (apex q p) ∧ ¬ Ccw q (T.loop q (apex p q)) (apex q p) := by
    by_picture [t.ccw, h.symm.triangle.ccw, T.ccw_loop t.ccw.ne₁₂.symm, ne, edge.not_linked t.rotate.farey,
      edge.not_linked h.symm.triangle.rotate.farey]
  have := edges _ _ t.farey
  have := edges _ _ h.symm.triangle.rotate.rotate.farey.symm
  exact (arcInter_le_add turn.1 turn.2 b).trans (by omega)

/-- Two probes cross at most six times. -/
theorem IsProbe.arcInter_le (hy : IsProbe y) (hz : IsProbe z) : T.arcInter y.chord z.chord ≤ 6 :=
  hy.arcInter_le_of_edges (n := 2) fun _ _ h => (T.arcInter_comm ..).trans_le <|
    hz.arcInter_le_of_edges (n := 0) fun _ _ k => (arcInter_eq_zero.2 (apart_of_farey k h)).le

/-! ## The probes hang together -/

/-- If one side of a triangle is in the interval and the others are not, then its flip leaves the interval. -/
private theorem edge_mem_or (hU : IsUncrossed {y | IsProbe y} U) (t : FareyTriangle p q r) (h : T.point (p, q) ∈ U) :
    T.point (q, r) ∈ U ∨ T.point (r, p) ∈ U := by
  by_contra! out
  obtain rfl := t.apex_eq
  have rev {p q : Cusp} (e : Farey p q) : T.point (q, p) ∈ U ↔ T.point (p, q) ∈ U :=
    rev_edge (T := T) e ▸ hU.rev_mem _ (isProbe_edge e)
  have e := t.farey
  have t' := e.symm.triangle
  have h' := (rev e).2 h
  have ne : T.point (q, p) ≠ T.point (p, q) := rev_edge (T := T) e ▸ Circle.rev_ne _
  have differ {z : T.Circle} (hz : z ∉ U) := And.intro (ne_of_mem_of_not_mem h hz) (ne_of_mem_of_not_mem h' hz)
  have pr := mt (rev t.rotate.rotate.farey).1 out.2
  have rq := mt (rev t.rotate.farey).1 out.1
  have ps : T.point (p, apex q p) ∈ U := by_contra fun k => hU.interval _ h _ h' _ k _ out.1 (by
    by_picture [ne, differ k, differ out.1, not_ccw_corner (T := T) t'.rotate e.symm,
      not_ccw_corner (T := T) t.rotate e])
  have qs : T.point (q, apex q p) ∈ U := by_contra fun k => hU.interval _ h _ h' _ k _ pr (by
    by_picture [ne, differ k, differ pr, not_ccw_corner (T := T) t' e, not_ccw_corner (T := T) t e.symm])
  have sp := (rev t'.rotate.farey).2 ps
  have sq := (rev t'.rotate.rotate.farey).1 qs
  by_cases k : T.point (flipped p q) ∈ U
  · exact hU.interval _ h _ k _ out.2 _ rq
      (by by_picture [ccw_flipped (T := T) e, differ out.2, differ rq, not_ccw_corner (T := T) t.rotate.rotate e])
  · rw [← hU.rev_mem _ (isProbe_flipped e), rev_flipped e] at k
    exact hU.interval _ sq _ sp _ k _ out.2 (by
      by_picture [ccw_flipped (T := T) e.symm, ne_of_mem_of_not_mem sq out.2, ne_of_mem_of_not_mem sp out.2,
        not_ccw_corner (T := T) t'.rotate.rotate t.rotate.rotate.farey])

/-- A line that crosses no probe has them all on one side. -/
theorem IsUncrossed.probe_mem_iff (hU : IsUncrossed {y | IsProbe y} U) (hy : IsProbe y) (hz : IsProbe z) :
    y ∈ U ↔ z ∈ U := by
  have compl {U : Set T.Circle} (hU : IsUncrossed {y | IsProbe y} U) : IsUncrossed {y | IsProbe y} Uᶜ :=
    ⟨fun a ha b hb c hc d hd l => hU.interval c (not_not.1 hc) d (not_not.1 hd) a ha b hb l.symm,
      fun w hw => not_congr (hU.rev_mem w hw)⟩
  have all {U : Set T.Circle} (hU : IsUncrossed {y | IsProbe y} U) (base : T.point (⊤, 0) ∈ U) {y : T.Circle}
      (hy : IsProbe y) : y ∈ U := by
    have edge {p q : Cusp} (e : Farey p q) : T.point (p, q) ∈ U :=
      farey_base.induction (P := fun p q => T.point (p, q) ∈ U) base
        (fun _ _ e h => rev_edge (T := T) e ▸ (hU.rev_mem _ (isProbe_edge e)).2 h)
        (fun _ _ _ t h => by_contra fun out =>
          (edge_mem_or (compl hU) t.rotate out).elim (· ((edge_mem_or hU t h).resolve_left out)) (· h)) e
    obtain ⟨p, q, e, rfl | rfl⟩ := hy
    · exact edge e
    by_contra out
    have out' := mt (hU.rev_mem _ (isProbe_flipped e)).1 out
    rw [rev_flipped e] at out'
    have t := e.triangle.rotate.rotate
    have t' := e.symm.triangle.rotate.rotate
    have ne : T.point (apex p q, p) ≠ T.point (apex q p, q) := fun eq => by
      obtain ⟨γ, hγ, (h₁ : γ (apex p q) = apex q p), (h₂ : γ p = q)⟩ :=
        (point_eq_point_iff (a := (apex p q, p)) (b := (apex q p, q)) (isArc_of_farey t.farey)
          (isArc_of_farey t'.farey)).1 eq
      have := modular.apex_apply (deck_le_modular hγ) t.farey
      rw [h₁, h₂, t.apex_eq, t'.apex_eq] at this
      exact e.ne (eq_of_deck_swap hγ h₂ this.symm)
    refine hU.interval _ (edge t.farey) _ (edge t'.farey) _ out _ out' ?_
    by_picture [ccw_flipped (T := T) e, ne, not_ccw_corner (T := T) t t'.farey, ccw_flipped (T := T) e.symm,
      not_ccw_corner (T := T) t' t.farey]
  by_cases base : T.point (⊤, 0) ∈ U
  exacts [iff_of_true (all hU base hy) (all hU base hz), iff_of_false (all (compl hU) base hy) (all (compl hU) base hz)]

theorem probe_side_iff (none : ∀ y, IsProbe y → ¬ y.Transverse w) (hy : IsProbe y) (hz : IsProbe z) :
    Ccw w y w.rev ↔ Ccw w z w.rev :=
  IsUncrossed.probe_mem_iff (U := w.side)
    ⟨fun a (ha : Ccw w a w.rev) b (hb : Ccw w b w.rev) c (hc : ¬ Ccw w c w.rev) d (hd : ¬ Ccw w d w.rev) => by
      by_picture [ha, hb, hc, hd],
    fun y hy => show Ccw w y.rev w.rev ↔ Ccw w y w.rev by by_picture [w.rev_ne, ends y w, none y hy]⟩ hy hz

/-- Every probe is crossed by another. -/
theorem IsProbe.exists_follows (hy : IsProbe y) : ∃ z, IsProbe z ∧ z.Follows y := by
  by_contra! none
  have none (z : T.Circle) (hz : IsProbe z) : ¬ z.Transverse y ∧ ¬ z.Transverse y.rev := by
    by_picture [back y, back z, none z hz, none _ hz.rev]
  have on {z : T.Circle} (hz : IsProbe z) : z = y ∨ z = y.rev := by
    by_picture [back y, probe_side_iff (fun z hz => (none z hz).1) hy hz,
      probe_side_iff (fun z hz => (none z hz).2) hy hz]
  have t := farey_base.triangle
  by_picture [ccw_flipped (T := T) farey_base, on (isProbe_flipped farey_base), on (isProbe_edge t.rotate.rotate.farey),
    on (isProbe_edge t.rotate.farey.symm)]

/-- **The probes fill the surface.** Otherwise the walls of all edges would lie on one side of the wall `x`. -/
theorem exists_probe_transverse (x : T.Circle) : ∃ y, IsProbe y ∧ ∃ w ∈ x.walls, y.Transverse w := by
  by_contra! none
  have same (p : Cusp) {y z : T.Circle} (hy : IsProbe y) (hz : IsProbe z) (h : Ccw x (T.push (T.position p) y) x.rev) :
      Ccw x (T.push (T.position p) z) x.rev := by
    have pi := inv_mem (push_mem_pi (T.position_mem p))
    rw [← ccw_map (pi_le_mod pi), ← Circle.rev_apply (pi_le_mod pi), ← Perm.mul_apply, inv_mul_cancel] at h ⊢
    exact (probe_side_iff (fun y hy => none y hy _ (Circle.apply_mem_walls pi x.self_mem_walls)) hy hz).1 h
  have rev (p q : Cusp) (e : Farey p q) (h : Ccw x (T.wall (p, q)) x.rev) : Ccw x (T.wall (q, p)) x.rev := by
    rw [show T.wall (q, p) = _ from (isArc_of_farey (a := (p, q)) e).wall_swap, wall,
      Circle.rev_apply (pi_le_mod (push_mem_pi (T.position_mem _)))]
    exact same p (isProbe_edge e) (isProbe_edge e).rev h
  have inside {u v : T.Circle} (ne : u ≠ v) : ∃ p q, Farey p q ∧ Ccw u (T.wall (p, q)) v := by
    obtain ⟨_, pi, h, -⟩ := Circle.exists_apply_inside (T.wall (⊤, 0)) ne
    obtain ⟨γ, hγ, rfl⟩ := mem_pi_iff.1 pi
    exact ⟨_, _, (sameArc_smul hγ (⊤, 0)).farey farey_base, (wall_deck_smul hγ _).symm ▸ h⟩
  obtain ⟨p, q, e, left⟩ := inside x.rev_ne.symm
  obtain ⟨u, v, e', right⟩ := inside x.rev_ne
  have left : Ccw x (T.wall (u, v)) x.rev := e.induction (P := fun p q => Ccw x (T.wall (p, q)) x.rev) left rev
    (fun p q _ t h => same q (isProbe_edge t.farey.symm) (isProbe_edge t.rotate.farey) (rev p q t.farey h)) e'
  by_picture [left, right]

end Lines

end MappingClasses
