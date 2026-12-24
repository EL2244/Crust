import MappingClasses.Closed.Periodic.Shorten.Probes
import MappingClasses.Closed.Periodic.Shorten.Pinches
import MappingClasses.Closed.Periodic.Intersections

/-!
# The weight of an arc that passes near the base point

The probes are short, and we use their walls to say what lies near the base point of the universal cover. Call a wall
*central* if it is one of them, or crosses one within nine periods of the end of another. A curve has only a few central
walls for each of its crossings with the probes. Every other wall is far from the base point, in the sense that one of
its sides is *remote*: it contains at most one end of a probe.

Now let an arc cross a probe at the puncture, next to another probe. Its crossings with an edge are bounded by the walls
that separate it from its push along that edge (`Shorten/Pinches`). Such a wall cannot be far from both ends of the
edge. So the weight of the arc is bounded in terms of the number of central walls.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Lines

variable {T : Triangulation} [T.IsClosed] {b c e ℓ r s w x y z : T.Circle} {n : ℕ}

/-- `z` follows `y`, and begins within nine periods of the point `r`. -/
structure Near (y r z : T.Circle) : Prop where
  follows : z.Follows y
  left : Ccw y r y.rev
  lower : Ccw y (slide y 9 r) z
  upper : Ccw y (slide y 9 z) r

/-- Each crossing on the surface has few walls near a point. -/
theorem exists_finset_near (c y r : T.Circle) :
    ∃ s : Finset T.Circle, s.card ≤ y.inter c * 36 ∧ ∀ z ∈ c.walls, Near y r z → z ∈ s := by
  classical
  let orbit := Quotient.mk (Perm.SameCycle.setoid y.push)
  have fin : (orbit '' y.across c).Finite := (y.across c).eq_empty_or_nonempty.elim (by simp [·])
    fun ⟨_, h⟩ => Set.finite_of_ncard_pos (inter_pos h.1 h.2)
  have pick (O) : ∃ u, ∀ z, Near y r z → orbit z = O → Near y r u ∧ orbit u = O := by
    by_cases h : ∃ u, Near y r u ∧ orbit u = O
    exacts [h.imp fun _ h _ _ _ => h, ⟨y, fun z h₁ h₂ => (h ⟨z, h₁, h₂⟩).elim⟩]
  choose u hu using pick
  refine ⟨(fin.toFinset ×ˢ Finset.range 36).image fun p => slide y (p.2 - 18) (u p.1), Finset.card_image_le.trans ?_,
    fun z mem near => ?_⟩
  · rw [Finset.card_product, Finset.card_range, ← Set.ncard_eq_toFinset_card _ fin]
    exact le_rfl
  have bound {z : T.Circle} {k : ℤ} (h : Near y r z) (h' : Near y r (slide y k z)) : k < 18 := not_le.1 fun le => by
    have lt : Ccw y (slide y 18 z) (slide y k z) := Ccw.trans (by simpa using ccw_slide y 9 h.upper) h'.lower
    rcases le.eq_or_lt with rfl | le
    exacts [not_ccw_self_right lt, lt.asymm (ccw_slide_of_lt h.follows.1 le)]
  obtain ⟨near', same⟩ := hu _ z near rfl
  obtain ⟨k, (eq : slide y k _ = z)⟩ := Quotient.exact same
  have h₁ := bound (k := k) near' (by rwa [eq])
  have h₂ := bound (k := -k) (z := slide y k (u (orbit z))) (by rwa [eq]) (by simpa using near')
  refine Finset.mem_image.2 ⟨(orbit z, (k + 18).toNat),
    Finset.mem_product.2 ⟨fin.mem_toFinset.2 ⟨z, ⟨mem, near.follows⟩, rfl⟩,
    Finset.mem_range.2 (by dsimp only; omega)⟩, ?_⟩
  rwa [show (((k + 18).toNat : ℕ) : ℤ) - 18 = k by omega]

/-- The wall is a probe, or crosses one near the end of another. -/
def Central (w : T.Circle) : Prop := IsProbe w ∨ ∃ y r, IsProbe y ∧ IsProbe r ∧ (Near y r w ∨ Near y r w.rev)

/-- A curve that has few crossings with the probes has few central walls. -/
theorem exists_finset_central {F : Finset T.Circle} (listed : ∀ y, IsProbe y → y ∈ F) (few : ∀ y ∈ F, c.inter y ≤ n) :
    ∃ s : Finset T.Circle, s.card ≤ F.card + 2 * (F.card * F.card * (n * 36)) ∧ ∀ w ∈ c.walls, Central w → w ∈ s := by
  classical
  choose s short near using exists_finset_near c
  let S := (F ×ˢ F).biUnion fun p => s p.1 p.2
  have card : S.card ≤ F.card * F.card * (n * 36) := F.card_product F ▸
    Finset.card_biUnion_le_card_mul _ _ _ fun p hp => (short p.1 p.2).trans
      (Nat.mul_le_mul_right _ ((inter_comm ..).trans_le (few _ (Finset.mem_product.1 hp).1)))
  refine ⟨F ∪ (S ∪ S.image Circle.rev), ?_, fun w mem central => Finset.mem_union.2 (central.imp (listed w) ?_)⟩
  · have := Finset.card_union_le F (S ∪ S.image Circle.rev)
    have := Finset.card_union_le S (S.image Circle.rev)
    have := Finset.card_image_le (s := S) (f := Circle.rev)
    omega
  rintro ⟨y, r, hy, hr, h⟩
  have all (z : T.Circle) (mem : z ∈ c.walls) (h : Near y r z) : z ∈ S :=
    Finset.mem_biUnion.2 ⟨(y, r), Finset.mem_product.2 ⟨listed y hy, listed r hr⟩, near y r z mem h⟩
  exact Finset.mem_union.2 (h.imp (all w mem) fun h =>
    Finset.mem_image.2 ⟨_, all _ (Circle.rev_mem_walls mem) h, w.rev_rev⟩)

/-- The two points lie on the left of `y`, within nine periods of each other. -/
structure Within (y r s : T.Circle) : Prop where
  left : Ccw y r y.rev ∧ Ccw y s y.rev
  close : Ccw y (slide y 9 r) s ∧ Ccw y (slide y 9 s) r

/-- Arcs that are many periods apart cross many times. -/
theorem within_of_arcInter_le (hr : Ccw y r y.rev) (hs : Ccw y s y.rev) (few : T.arcInter r.chord s.chord ≤ 6) :
    Within y r s := by
  have half {r s : T.Circle} (hr : Ccw y r y.rev) (hs : Ccw y s y.rev) (few : T.arcInter s.chord r.chord ≤ 6) :
      Ccw y (slide y 9 r) s := by
    have : Ccw y.rev r (slide y.rev (9 : ℕ) s) := Circle.ccw_pow_push_right (n := 9) (by simpa using hs.rotate.rotate)
      (by simpa using hr.rotate.rotate) (by omega)
    have : Ccw y.rev (slide y 9 r) s := by simpa [slide_along_rev] using ccw_slide y 9 this
    by_picture [hs, slide_side 9 hr, this]
  exact ⟨⟨hr, hs⟩, half hr hs (by rwa [arcInter_comm]), half hs hr few⟩

theorem within_of_between (hs : Ccw y s y.rev) (lower : Ccw y (slide y 1 s) r) (upper : ¬ Ccw y s r) :
    Within y r s := by
  have hr : Ccw y r y.rev := by by_picture [hs, lower, upper]
  exact ⟨⟨hr, hs⟩, by by_picture [hs, upper, (slide_moves (k := 9) y r (by omega)).1 hr],
    (ccw_slide_of_lt hs (by omega : (1 : ℤ) < 9)).trans lower⟩

/-- A wall that crosses a probe and ends between two such points is central. -/
theorem Within.central (W : Within y r s) (hy : IsProbe y) (hr : IsProbe r) (t : y.Transverse w)
    (parts : ¬ (Ccw w r w.rev ∧ Ccw w s w.rev) ∧ ¬ (Ccw w.rev r w ∧ Ccw w.rev s w)) : Central w := by
  have near {z : T.Circle} (follows : z.Follows y) (between : ¬ (Ccw y z r ∧ Ccw y z s) ∧ ¬ (Ccw y r z ∧ Ccw y s z)) :
      Near y r z := by
    have moves := (slide_moves (k := 9) y r (by omega)).1 W.left.1
    have iff {u : T.Circle} : Ccw y (slide y 9 u) (slide y 9 z) ↔ Ccw y u z := Circle.ccw_zpow_push_iff 9
    have moved := between.2
    rw [← iff, ← iff (u := s)] at moved
    exact ⟨follows, W.left.1, by by_picture [moves, W.close.1, follows.1.ne₁₂, between.1],
      by by_picture [moves, W.close.2, (slide_side 9 follows.1).ne₁₂, moved]⟩
  exact .inr ⟨y, r, hy, hr, (transverse_iff.1 t).imp (fun h => near h (by by_picture [h, W.left, parts]))
    fun h => near h (by by_picture [back w, h, W.left, parts])⟩

/-- A wall that crosses a probe and separates two probes on the same side of it is central. -/
theorem central_of_parts (hy : IsProbe y) (hr : IsProbe r) (hs : IsProbe s) (t : y.Transverse w)
    (side : Ccw y r y.rev ∧ Ccw y s y.rev ∨ Ccw y.rev r y ∧ Ccw y.rev s y) (parts : ¬ (Ccw w r w.rev ↔ Ccw w s w.rev)) :
    Central w := by
  rcases side with h | h
  · exact (within_of_arcInter_le h.1 h.2 (hr.arcInter_le hs)).central hy hr t (by by_picture [parts])
  · exact (within_of_arcInter_le (by simpa using h.1) (by simpa using h.2) (hr.arcInter_le hs)).central hy.rev hr
      (by by_picture [back y, t]) (by by_picture [parts])

/-- So is a wall that crosses two probes. -/
theorem central_of_two (hy : IsProbe y) (hz : IsProbe z) (h : y.Follows w) (h' : z.Follows w) (order : Ccw w y z) :
    Central w := by
  by_cases follows : z.Follows y
  swap
  · exact central_of_parts hy hz hz.rev (Linked.symm (.inl h)) (by by_picture [h, h', order, follows, ends y z])
      (by by_picture [h'])
  -- The wall ends within one period of `z` along `y`, or else between a translate of `z` and the end of `y`.
  have left := slide_side (-1) follows.1
  have later : Ccw y z (slide y (-1) z) := by simpa using ccw_slide_of_lt follows.1 (by omega : (-1 : ℤ) < 0)
  by_cases far : Ccw w (slide y (-1) z) w.rev
  · have few : T.arcInter y.rev.chord (slide y (-1) z).chord ≤ 6 := by
      obtain ⟨φ, lift, -, eq⟩ := mem_mod_iff.1 (zpow_push_mem_mod y (-1))
      have same (u : T.Circle) : T.SameArc (φ • u.chord) (slide y (-1) u).chord := by
        rw [slide, ← eq, act_apply lift]
        exact (u.isArc.map lift).sameArc_point
      have := arcInter_congr (same y.rev) (same z)
      rw [slide_rev_self, arcInter_smul lift] at this
      exact this ▸ hy.rev.arcInter_le hz
    exact (within_of_arcInter_le (by by_picture [follows]) (by by_picture [follows, left, later]) few).central hz hy.rev
      (Linked.symm (.inl h')) (by by_picture [h, far])
  · exact Within.central ⟨⟨follows.1, left⟩, ccw_slide_of_lt follows.1 (by omega),
      by simpa using ccw_slide_of_lt follows.1 (by omega : (0 : ℤ) < 9 + -1)⟩ hy hz (Linked.symm (.inl h))
        (by by_picture [h', far])

/-- The side of `w` contains at most one end of a probe. -/
def Remote (w : T.Circle) : Prop := ∃ y, ∀ r, IsProbe r → Ccw w r w.rev → r = y

/-- A wall that is not central has a remote side. -/
theorem remote_or_remote (h : ¬ Central w) : Remote w ∨ Remote w.rev := by
  have off {r : T.Circle} (hr : IsProbe r) : r ≠ w ∧ r ≠ w.rev :=
    ⟨fun eq => h (.inl (eq ▸ hr)), fun eq => h (.inl (by simpa [eq] using hr.rev))⟩
  by_cases crossed : ∃ y, IsProbe y ∧ y.Follows w
  · obtain ⟨y, hy, follows⟩ := crossed
    obtain ⟨z, hz, across⟩ := hy.exists_follows
    have alone {z : T.Circle} (hz : IsProbe z) (k : z.Follows w) : z = y := by
      by_picture [follows.1, k.1, mt (central_of_two hy hz follows k) h, mt (central_of_two hz hy k follows) h]
    have whole : Ccw w z.rev w.rev ↔ Ccw w z w.rev := by
      by_picture [back z, across, off hz, off hz.rev, alone hz, alone hz.rev]
    have all {r : T.Circle} (hr : IsProbe r) : r = y ∨ r = y.rev ∨ (Ccw w r w.rev ↔ Ccw w z w.rev) := by
      obtain k | k | k | k : r = y ∨ r = y.rev ∨ Ccw y r y.rev ∨ Ccw y.rev r y := by by_picture [y.rev_ne]
      · exact .inl k
      · exact .inr (.inl k)
      · exact .inr (.inr (not_not.1 (mt (central_of_parts hy hr hz (Linked.symm (.inl follows))
          (.inl ⟨k, across.1⟩)) h)))
      · rw [← whole]
        exact .inr (.inr (not_not.1 (mt (central_of_parts hy hr hz.rev (Linked.symm (.inl follows))
          (.inr ⟨k, across.2⟩)) h)))
    by_cases inside : Ccw w z w.rev
    exacts [.inr ⟨y.rev, fun r hr => by by_picture [back w, follows, inside, all hr]⟩,
      .inl ⟨y, fun r hr => by by_picture [follows, inside, all hr]⟩]
  have all {r : T.Circle} (hr : IsProbe r) := probe_side_iff (w := w) (fun y hy t =>
    (transverse_iff.1 (Linked.symm t)).elim (crossed ⟨_, hy, ·⟩) (crossed ⟨_, hy.rev, ·⟩)) hr (isProbe_edge farey_base)
  by_cases inside : Ccw w (T.point (⊤, 0)) w.rev
  exacts [.inr ⟨w, fun r hr => by by_picture [back w, inside, all hr]⟩,
    .inl ⟨w, fun r hr k => (inside ((all hr).1 k)).elim⟩]

variable (hℓ : IsProbe ℓ) (hr : IsProbe r) (follows : b.Follows ℓ) (W : Within ℓ r b)
include hℓ hr follows W

/-- If a remote side contains the arc `b`, then its wall is central. -/
theorem central_of_leaves (remote : Remote w) (leaves : Leaves w b) : Central w := by
  obtain ⟨y, only⟩ := remote
  by_cases on : w = ℓ ∨ w = ℓ.rev
  · exact .inl (on.elim (· ▸ hℓ) (· ▸ hℓ.rev))
  have t : ℓ.Transverse w := by by_picture [follows, w.rev_ne, leaves, on, ends w ℓ, only ℓ hℓ, only _ hℓ.rev]
  have outside : ¬ Ccw w r w.rev := by by_picture [t, only ℓ hℓ, only _ hℓ.rev, W.left.1, only r hr]
  exact W.central hℓ hr t ⟨fun h => outside h.1, fun h => leaves.1 h.2⟩

/-- A wall between the arc and its push along a probe is central at one end of the probe. -/
theorem central_or_central (he : IsProbe e) (first : Leaves (slide e 1 w) b) (last : Leaves w.rev b) :
    Central (slide e 1 w) ∨ Central w := by
  by_contra! none
  have none' : ¬ Central w.rev := fun h => none.2 <|
    h.imp (by simpa using ·.rev) fun ⟨y, r, hy, hr, h⟩ => ⟨y, r, hy, hr, by simpa using h.symm⟩
  obtain ⟨y, hy⟩ := (remote_or_remote none.1).resolve_left fun h => none.1 (central_of_leaves hℓ hr follows W h first)
  obtain ⟨z, hz⟩ := (remote_or_remote none.2).resolve_right fun h => none' (central_of_leaves hℓ hr follows W h last)
  have off : w ≠ e ∧ w ≠ e.rev := ⟨fun eq => none.2 (.inl (eq ▸ he)), fun eq => none.2 (.inl (eq ▸ he.rev))⟩
  have t : e.Transverse w := by
    have h₁ (k : Ccw w.rev e w) := hy e he (by simpa [rev_slide] using ccw_slide e 1 k)
    have h₂ (k : Ccw w.rev e.rev w) := hy _ he.rev (by simpa [rev_slide] using ccw_slide e 1 k)
    by_picture [e.rev_ne, off, w.rev_ne, ends w e, h₁, h₂, hz e he, hz _ he.rev]
  have t' : e.Transverse (slide e 1 w) := by simpa using transverse_slide e 1 t
  obtain ⟨s, hs, left, -⟩ := he.exists_follows
  have h₁ : ¬ Ccw w s w.rev := by by_picture [t, hz e he, hz _ he.rev, left, hz s hs]
  have h₂ : ¬ Ccw (slide e 1 w).rev s (slide e 1 w) := by
    by_picture [back (slide e 1 w), t', hy e he, hy _ he.rev, left, hy s hs]
  refine none.1 (Within.central (s := slide e 1 s) ⟨⟨left, slide_side 1 left⟩, ccw_slide_of_lt left (by omega),
    by simpa using ccw_slide_of_lt left (by omega : (0 : ℤ) < 9 + 1)⟩ he hs t' ⟨fun h => h₁ ?_, fun h => h₂ h.1⟩)
  simpa [rev_slide] using ccw_slide e (-1) h.2

/-- **The weight of the arc** `b` is bounded in terms of the number of its central walls. -/
theorem weight_le_of_central {S : Finset T.Circle} (central : ∀ w ∈ b.walls, Central w → w ∈ S) :
    weight b.chord.1 b.chord.2 ≤ T.size * (4 * S.card + 2) := by
  classical
  have missed {p q : Cusp} (edge : Farey p q) (apart : T.Apart ℓ.chord (p, q)) :
      T.arcInter (p, q) b.chord ≤ 2 * S.card := by
    have same := (isArc_of_farey (T := T) (a := (p, q)) edge).sameArc_point
    have he := isProbe_edge (T := T) edge
    generalize T.point (p, q) = e at same he
    rw [arcInter_congr same (.refl _), two_mul]
    refine (arcInter_le_card (s := S ∪ S.image (slide e 1)) (Linked.symm (.inl follows)) (apart.congr (.refl _) same)
      fun w mem first last => ?_).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_image_le _))
    obtain ⟨w, rfl⟩ : ∃ v, slide e 1 v = w := ⟨slide e (-1) w, by simp⟩
    have mod := pi_le_mod e.push_mem_pi
    have last : Leaves w.rev b := by
      simpa only [Leaves, slide, zpow_one, Circle.rev_apply mod, ccw_map mod] using last
    exact Finset.mem_union.2 ((central_or_central hℓ hr follows W he first last).imp (central _ mem)
      fun h => Finset.mem_image_of_mem _ (central w (by simpa using slide_mem_walls e (-1) mem) h))
  -- If `ℓ` crosses an edge, we go around by the other two sides of a triangle.
  have all {p q : Cusp} (edge : Farey p q) : T.arcInter (p, q) b.chord ≤ 4 * S.card + 2 := by
    by_cases apart : T.Apart ℓ.chord (p, q)
    · exact (missed edge apart).trans (by omega)
    have t := edge.triangle.rotate.rotate
    have h₁ := missed t.farey ((hℓ.apart_or edge.triangle).resolve_left apart).swap_right
    have h₂ := missed t.rotate.rotate.farey.symm
      ((hℓ.apart_or edge.triangle.rotate).resolve_right (apart ·.swap_right)).swap_right
    have same : T.SameArc (apex p q, p) (apex p q, T.loop (apex p q) p) := ⟨_, T.loop_mem _, T.loop_apply_self _, rfl⟩
    refine (arcInter_le_add t.ccw ?_ _).trans (by omega)
    by_picture [t.ccw, T.ccw_loop t.ccw.ne₁₂.symm,
      edge.not_linked (x := apex p q) (y := T.loop (apex p q) p) (same.farey t.farey)]
  have total := Finset.sum_le_sum (s := .univ) fun i _ =>
    ((crossings_eq_arcInter (T.over_liftEdge i) b.chord.1 b.chord.2).trans (T.arcInter_comm ..)).trans_le
      (all (T.over_liftEdge i).farey)
  simp only [sum_crossings, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at total
  omega

end Lines

end MappingClasses
