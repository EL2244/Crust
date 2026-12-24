import CircularFlows.Planar.Pixels

/-! # A planar graph is a minor of a grid

Cut every arc of a drawing into thirds. A vertex and the thirds next to it form a star. The stars are disjoint compact sets,
and so are the middle thirds, each of which meets only the stars of its two ends. All this remains true on a fine grid,
where it exhibits the graph as a minor. -/

namespace CircularFlows
open CircularFlows Set

variable {V W A : Type} {G : SimpleGraph V}

/-- Suppose that in a graph `Γ` the vertices of `G` have disjoint stars, and its edges have disjoint links, each of which
joins the stars of its ends `u e` and `v e` and meets no other. Then an orientation of `G` is a minor of `Γ`. -/
theorem exists_minor_of_links {Γ : Multigraph W A} {u v : G.edgeSet → V} (ends : ∀ e, s(u e, v e) = e.1)
    (root : V → W) (star : V → Set W) (link : G.edgeSet → Set W)
    (stars : ∀ {x y w}, w ∈ star x → w ∈ star y → x = y) (links : ∀ {e e' w}, w ∈ link e → w ∈ link e' → e = e')
    (meets : ∀ {x e w}, w ∈ star x → w ∈ link e → x = u e ∨ x = v e)
    (joins : ∀ e, ∃ p q, Γ.ReachableIn (star (u e)) (root (u e)) p ∧ Γ.ReachableIn (link e) p q ∧
      Γ.ReachableIn (star (v e)) (root (v e)) q) :
    ∃ H : Multigraph V G.edgeSet, (∀ e, H.ends e = e.1) ∧ Nonempty (H.Minor Γ) := by
  -- A vertex gets the component of its root in its star. The rest of each link goes to the first end of its edge.
  let Core (x : V) (w : W) := Γ.ReachableIn (star x) (root x) w
  let branch (x : V) : Set W := {w | Core x w ∨ ∃ e, u e = x ∧ w ∈ link e ∧ ¬Core (v e) w}
  have disjoint {x y w} : w ∈ branch x → w ∈ branch y → x = y := by
    rintro (hx | ⟨e, rfl, he, out⟩) (hy | ⟨e', rfl, he', out'⟩)
    · exact stars hx.mem hy.mem
    · exact (meets hx.mem he').resolve_right fun eq => out' (eq ▸ hx)
    · exact ((meets hy.mem he).resolve_right fun eq => out (eq ▸ hy)).symm
    · rw [links he he']
  let In (x : V) (w : W) := Γ.ReachableIn (branch x) (root x) w
  have of_core {x w} (h : Core x w) : In x w := h.mono fun _ => Or.inl
  -- Follow a link from its first end. Where it first reaches the core of the second, it uses an edge between the two sets.
  have exists_edge (e : G.edgeSet) : ∃ a x y, s(x, y) = e.1 ∧ In x (Γ.tail a) ∧ In y (Γ.head a) := by
    by_contra none
    obtain ⟨p, q, first, across, second⟩ := joins e
    have stays {w} (h : Γ.ReachableIn (link e) p w) : In (u e) w := by
      refine h.spreads (of_core first) fun a _ _ eq _ reached before => ?_
      refine before.step a eq (.inr ⟨e, rfl, reached.mem, fun core => none ?_⟩)
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Γ.ends_eq_iff.1 eq
      exacts [⟨a, _, _, ends e, before, of_core core⟩, ⟨a, _, _, Sym2.eq_swap.trans (ends e), of_core core, before⟩]
    exact (G.mem_edgeSet.1 (ends e ▸ e.2)).ne (disjoint (stays across).mem (.inl second))
  choose a x y eq tail head using exists_edge
  refine ⟨⟨x, y⟩, eq, ⟨branch, root, ⟨a, fun e e' same => Subtype.ext ?_⟩, disjoint, tail, head⟩⟩
  rw [← eq, ← eq, disjoint (tail e).mem (same ▸ (tail e').mem), disjoint (head e).mem (same ▸ (head e').mem)]

/-- **Some orientation of a planar graph is a minor of a grid.** -/
theorem exists_grid_minor [Finite V] [Finite G.edgeSet] (planar : G.IsPlanar) :
    ∃ (N : ℕ) (H : Multigraph V G.edgeSet), (∀ e, H.ends e = e.1) ∧ Nonempty (H.Minor (grid N)) := by
  obtain ⟨D⟩ := planar
  -- The arc of `e` runs from `u e` to `v e`.
  have runs (e : G.edgeSet) : ∃ u v, s(u, v) = e.1 ∧ D.arc e 0 = D.point u ∧ D.arc e 1 = D.point v := by
    obtain ⟨u, v, eq⟩ : ∃ u v, e.1 = s(u, v) := Sym2.exists.1 ⟨_, rfl⟩
    have := D.arc_ends e
    rw [eq, Sym2.map_mk, Sym2.eq_iff] at this
    exact this.elim (⟨u, v, eq.symm, ·⟩) (⟨v, u, Sym2.eq_swap.trans eq.symm, ·⟩)
  choose u v ends start stop using runs
  have continuous (e) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : ContinuousOn (D.arc e) (Icc a b) :=
    (D.arc_continuous e).mono (Icc_subset_Icc ha hb)
  let star (x : V) : Set (ℝ × ℝ) :=
    {D.point x} ∪ (⋃ e : {e // u e = x}, D.arc e '' Icc 0 (1 / 3)) ∪ ⋃ e : {e // v e = x}, D.arc e '' Icc (2 / 3) 1
  let middle (e : G.edgeSet) : Set (ℝ × ℝ) := D.arc e '' Icc (1 / 3) (2 / 3)
  have compact : ∀ i, IsCompact (Sum.elim star middle i) := by
    have piece (e) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) := isCompact_Icc.image_of_continuousOn (continuous e ha hb)
    rintro (x | e)
    · exact (isCompact_singleton.union (isCompact_iUnion fun _ => piece _ le_rfl (by norm_num))).union
        (isCompact_iUnion fun _ => piece _ (by norm_num) le_rfl)
    · exact piece e (by norm_num) (by norm_num)
  have in_star {x z} (h : z ∈ star x) : z = D.point x ∨
      ∃ e, ∃ t ∈ Ioo (0 : ℝ) 1, D.arc e t = z ∧ (u e = x ∧ t ≤ 1 / 3 ∨ v e = x ∧ 2 / 3 ≤ t) := by
    obtain (h | h) | h := h
    · exact .inl h
    · obtain ⟨⟨e, rfl⟩, t, ht, rfl⟩ := mem_iUnion.1 h
      obtain rfl | pos := ht.1.eq_or_lt
      exacts [.inl (start e), .inr ⟨e, t, ⟨pos, by linarith [ht.2]⟩, rfl, .inl ⟨rfl, ht.2⟩⟩]
    · obtain ⟨⟨e, rfl⟩, t, ht, rfl⟩ := mem_iUnion.1 h
      obtain rfl | lt := ht.2.eq_or_lt
      exacts [.inl (stop e), .inr ⟨e, t, ⟨by linarith [ht.1], lt⟩, rfl, .inr ⟨rfl, ht.1⟩⟩]
  have inner {t : ℝ} (h : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨N, pixel, T, faithful, walk⟩ := exists_pixels compact
  refine ⟨N, exists_minor_of_links ends (fun x => pixel (D.point x)) (fun x => T (.inl x)) (fun e => T (.inr e))
    (fun hx hy => ?_) (fun he he' => ?_) (fun hx he => ?_) fun e => ?_⟩
  · -- The stars are disjoint.
    obtain ⟨z, hx, hy⟩ := faithful hx hy
    obtain rfl | ⟨e, t, ht, rfl, side⟩ := in_star hx <;> obtain eq | ⟨e', t', ht', eq, side'⟩ := in_star hy
    · exact D.point_injective eq
    · exact (D.arc_ne_point _ _ ht' _ eq).elim
    · exact (D.arc_ne_point _ _ ht _ eq).elim
    · obtain ⟨rfl, rfl⟩ := D.no_crossing _ _ _ ht' _ ht eq
      obtain ⟨rfl, h⟩ | ⟨rfl, h⟩ := side <;> obtain ⟨rfl, h'⟩ | ⟨rfl, h'⟩ := side' <;>
        first | rfl | exact absurd h (by linarith only [h'])
  · -- So are the middle thirds.
    obtain ⟨_, ⟨t, ht, rfl⟩, t', ht', eq⟩ := faithful he he'
    exact (D.no_crossing _ _ _ (inner ht) _ (inner ht') eq.symm).1
  · -- A middle third meets only the stars of its ends.
    obtain ⟨_, hx, t, ht, rfl⟩ := faithful hx he
    obtain eq | ⟨e', t', ht', eq, side⟩ := in_star hx
    · exact (D.arc_ne_point _ _ (inner ht) _ eq).elim
    · obtain ⟨rfl, -⟩ := D.no_crossing _ _ _ ht' _ (inner ht) eq
      exact side.imp (·.1.symm) (·.1.symm)
  · -- The three thirds of an arc become three walks.
    simp only [← start, ← stop]
    exact ⟨_, _,
      walk (.inl (u e)) _ 0 (1 / 3) (by norm_num) (continuous e le_rfl (by norm_num))
        fun t ht => .inl (.inr (mem_iUnion.2 ⟨⟨e, rfl⟩, t, ht, rfl⟩)),
      walk (.inr e) _ (1 / 3) (2 / 3) (by norm_num) (continuous e (by norm_num) (by norm_num)) fun t ht => ⟨t, ht, rfl⟩,
      (walk (.inl (v e)) _ (2 / 3) 1 (by norm_num) (continuous e (by norm_num) le_rfl)
        fun t ht => .inr (mem_iUnion.2 ⟨⟨e, rfl⟩, t, ht, rfl⟩)).symm⟩

end CircularFlows
