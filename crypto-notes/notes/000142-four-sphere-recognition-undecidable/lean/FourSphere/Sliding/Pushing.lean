import FourSphere.Sliding.Dragging
import FourSphere.Groups.Defs
import FourSphere.Homotopy.Codimension

/-!
# Pushing points around loops, by an algorithm

A homeomorphism that drags a point around a loop appends that loop to every path that ends at the point. We fix one
untwisted dragging for each letter, and compose them as a word prescribes. If the word can be shrunk, then the product
is a slide that never touches the point.
-/
namespace FourSphere.Sliding

open Set Metric Equiv Complexity

variable {α G : Type} [Coded α] [Group G] {Ω U J : Set (R 4)} {h k : Perm (R 4)} {b : R 4} {τ τ' : R 4 → G}

/-! ## The tracks of the points -/

/-- The homeomorphism `h` acts on paths as if it moved each point `x` along a track that reads `τ x`. -/
structure HasTracks (m : Holonomy Ω G) (h : Perm (R 4)) (τ : R 4 → G) : Prop where
  isMap : IsMap h Ω Ω
  hol_image : ∀ {x y : Ω} (p : Path x y), τ x * m.hol (p.image isMap) = m.hol p * τ y

theorem HasTracks.one (m : Holonomy Ω G) : HasTracks m 1 fun _ => 1 :=
  ⟨.inclusion Subset.rfl, fun _ => (one_mul _).trans (mul_one _).symm⟩

theorem HasTracks.mul {m : Holonomy Ω G} (hk : HasTracks m k τ') (hh : HasTracks m h τ) :
    HasTracks m (k * h) fun x => τ x * τ' (h x) := by
  refine ⟨hk.isMap.comp hh.isMap, fun p => ?_⟩
  rw [← mul_assoc, ← hh.hol_image p, mul_assoc, mul_assoc]
  exact congrArg _ (hk.hol_image (p.image hh.isMap))

/-- If every point can go straight to its image, then the straight segments are tracks. -/
theorem exists_straight_tracks (m : Holonomy Ω G) (hh : IsMove Ω h)
    (straight : ∀ x ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (h x - x) ∈ Ω) :
    ∃ τ, HasTracks m h τ ∧ (∀ x, h x = x → τ x = 1) ∧
      ∀ {x y : Ω} (p : Path x y), (∀ t, (p t).1 = x.1 + t.1 • (h x - x.1)) → τ x = m.hol p := by
  classical
  have cont := hh.continuous
  have isMap : IsMap h Ω Ω := .of_continuous cont fun _ => hh.mem_iff.2
  have cylinder : IsMap (fun a : ℝ × R 4 => a.2 + a.1 • (h a.2 - a.2)) (Icc 0 1 ×ˢ Ω) Ω :=
    .of_continuous (by fun_prop) fun a ha => straight _ ha.2 _ ha.1
  let K := cylinder.toHomotopy (.inclusion Subset.rfl) isMap (by simp)
  let τ (x) := if hx : x ∈ Ω then m.hol (K.evalAt ⟨x, hx⟩) else 1
  have track (x : Ω) : τ x = m.hol (K.evalAt x) := dite_eq_left x.2
  have reads {x y : Ω} (p : Path x y) (e : ∀ t, (p t).1 = x.1 + t.1 • (h x - x.1)) : τ x = m.hol p :=
    (track x).trans (m.hol_congr fun t => (e t).symm)
  refine ⟨τ, ⟨isMap, fun p => ?_⟩, fun x fixed => ?_, reads⟩
  · rw [track, track]
    exact m.hol_square K p
  · by_cases hx : x ∈ Ω
    exacts [(reads (.refl ⟨x, hx⟩) (by simp [fixed])).trans (m.hol_refl _), dite_eq_right hx]

/-- The track of a dragged point is the path along which it is dragged. -/
theorem Drags.exists_tracks {x y : U} {p : Path x y} (drags : Drags U h p) (m : Holonomy Ω G) (sub : U ⊆ Ω) :
    ∃ τ, HasTracks m h τ ∧ τ x = m.hol (p.mono sub) ∧ ∀ z ∉ U, τ z = 1 := by
  induction drags with
  | @step B k x y p hB hk _ _ e inside =>
    have le := hB.subset.trans sub
    obtain ⟨τ, tracks, still, reads⟩ := exists_straight_tracks m (hk.mono le) fun z hz s hs => by
      by_cases mem : z ∈ B
      · exact le (hB.convex.add_smul_sub_mem mem (hk.mem_iff.2 mem) hs)
      · simpa [hk.apply_eq mem] using hz
    let segment := hB.convex.path ⟨x, p.source_mem inside⟩ ⟨y, p.target_mem inside⟩
    refine ⟨τ, tracks, (reads (segment.mono le) fun t => (hB.convex.coe_path_apply _ _ t).trans (by simp [e])).trans ?_,
      fun z hz => still z (hk.apply_eq fun mem => hz (hB.subset mem))⟩
    have simple := hB.convex.isSimplyConnected ⟨x, p.source_mem inside⟩
    exact m.hol_homotopic ((simple.homotopic segment (p.restrict inside)).mono le)
  | @trans _ _ _ _ _ p q first _ ih ih' =>
    obtain ⟨τ, tracks, reads, still⟩ := ih
    obtain ⟨τ', tracks', reads', still'⟩ := ih'
    refine ⟨_, tracks'.mul tracks, ?_, fun z hz => ?_⟩
    · rw [first.apply_eq, reads, reads', Path.mono_trans, m.hol_trans]
    · rw [first.isSlide.isMove.apply_eq hz, still z hz, still' z hz, mul_one]

/-! ## Pushing finitely many points -/

/-- A homotopy in an open set of `ℝ⁴` can avoid finitely many points. -/
theorem homotopic_of_diff_finite (isOpen : IsOpen Ω) (finite : J.Finite) {b : ↥(Ω \ J)} {p q : Path b b}
    (h : (p.mono sdiff_subset).Homotopic (q.mono sdiff_subset)) : p.Homotopic q := by
  -- We may replace `Ω` by the component of `b`, in which the homotopy stays.
  obtain ⟨H⟩ := h
  let P := connectedComponentIn Ω b
  have stays (a) : (H a).1 ∈ P := (isPreconnected_range H.continuous.subtype_val).subset_connectedComponentIn
    ⟨(0, 0), by simp⟩ (range_subset_iff.2 fun a => (H a).2) ⟨a, rfl⟩
  have hP : IsOpen P := isOpen.connectedComponentIn
  obtain ⟨m⟩ := (hP.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 b.2.1)).nonempty_marking
    ⟨b, mem_connectedComponentIn b.2.1⟩
  obtain ⟨m', restricts⟩ := m.exists_diff_finite hP finite
  have hp (t) : (p t).1 ∈ P \ J := ⟨by simpa using stays (0, t), (p t).2.2⟩
  have hq (t) : (q t).1 ∈ P \ J := ⟨by simpa using stays (1, t), (q t).2.2⟩
  have same : m'.hol (p.restrict hp) = m'.hol (q.restrict hq) := restricts ▸ m.hol_homotopic ⟨{
    toFun a := ⟨H a, stays a⟩
    continuous_toFun := by fun_prop
    map_zero_left t := Subtype.ext (congrArg Subtype.val (H.apply_zero t) :)
    map_one_left t := Subtype.ext (congrArg Subtype.val (H.apply_one t) :)
    prop' s t ht := Subtype.ext (congrArg Subtype.val (H.eq_fst s ht) :) }⟩
  exact (m'.injective same).mono (sdiff_subset_sdiff_left (connectedComponentIn_subset Ω b))

/-- The homeomorphism `h` pushes each point `x` of `S` around a loop that reads `c x`, and holds the other points of `J`
still. It does so without twisting: wherever these loops can be shrunk, it is a slide that does not touch `J`. -/
structure Pushes (m : Holonomy Ω G) (J S : Set (R 4)) (h : Perm (R 4)) (c : R 4 → G) : Prop where
  tracks : ∃ τ, HasTracks m h τ ∧ (∀ x ∈ S, τ x = c x) ∧ ∀ x ∈ J \ S, τ x = 1
  isSlide : ∀ Ω', IsOpen Ω' → ∀ sub : Ω ⊆ Ω', (∀ x ∈ S, m.DiesIn sub (c x)) → IsSlide (Ω' \ J) h

theorem pushes_of_drags (m : Holonomy Ω G) (finite : J.Finite) (hb : b ∈ Ω \ (J \ {b}))
    {p : Path (X := ↥(Ω \ (J \ {b}))) ⟨b, hb⟩ ⟨b, hb⟩} (drags : Drags _ h p) (untwisted : IsSlide (univ \ {b}) h)
    {c : R 4 → G} (reads : m.hol (p.mono sdiff_subset) = c b) : Pushes m J {b} h c := by
  obtain ⟨τ, tracks, at_b, still⟩ := drags.exists_tracks m sdiff_subset
  refine ⟨⟨τ, tracks, by rintro _ rfl; exact at_b.trans reads, fun x hx => still x fun h => h.2 hx⟩,
    fun Ω' hΩ' sub dies => ?_⟩
  have others : (J \ {b}).Finite := finite.subset sdiff_subset
  have le : Ω \ (J \ {b}) ⊆ Ω' \ (J \ {b}) := sdiff_subset_sdiff_left sub
  have isOpen := hΩ'.sdiff others.isClosed
  have null : (p.mono le).Homotopic (.refl _) :=
    homotopic_of_diff_finite hΩ' others (dies b rfl _ (p.mono sdiff_subset) (by rw [reads]))
  exact (((drags.mono le).isTwist isOpen null).isSlide isOpen (le hb) untwisted).mono
    fun x hx => ⟨hx.1.1, fun h => hx.1.2 ⟨h, hx.2⟩⟩

/-- An algorithm pushes the points of `S` around the loops `c a`, by homeomorphisms that all move only one compact
set. -/
def CanPush (m : Holonomy Ω G) (J S : Set (R 4)) (c : α → R 4 → G) : Prop :=
  ∃ (h : α → Perm (R 4)) (C : Set (R 4)), (EffectiveMap fun a => ⇑(h a)) ∧ IsCompact C ∧ C ⊆ Ω \ J ∧
    ∀ a, IsMove C (h a) ∧ Pushes m J S (h a) (c a)

theorem canPush_point (m : Marking Ω G) (isOpen : IsOpen Ω) (finite : J.Finite) (hb : b ∈ Ω) (rb : IsRational b)
    {c : α → R 4 → G} (hc : IsComputableWord fun a => c a b) : CanPush m.toHolonomy J {b} c := by
  obtain ⟨n, g, word, computable, spells⟩ := hc
  have others : (J \ {b}).Finite := finite.subset sdiff_subset
  have hU := isOpen.sdiff others.isClosed
  have mem : b ∈ Ω \ (J \ {b}) := ⟨hb, fun h => h.2 rfl⟩
  obtain ⟨m', restricts⟩ := m.exists_diff_finite isOpen others
  choose h p drags reads untwisted using
    fun l : Fin n × Bool => exists_drags_untwisted m' hU ⟨b, mem⟩ rb (cond l.2 (g l.1) (g l.1)⁻¹)
  choose C compact sub moves using fun l => ((drags l).isSlide.isMove.inter (untwisted l).isMove).exists_compact
  have product (w : Word n) : IsMove (⋃ l, C l) (w.reverse.map h).prod ∧ IsSlide (univ \ {b}) (w.reverse.map h).prod ∧
      ∃ q : Path (X := ↥(Ω \ (J \ {b}))) ⟨b, mem⟩ ⟨b, mem⟩,
        Drags _ (w.reverse.map h).prod q ∧ m'.hol q = FreeGroup.evalWord g w := by
    induction w with
    | nil => exact ⟨.one, .one, _, .one hU rb, m'.hol_refl _⟩
    | cons l w ih =>
      obtain ⟨move, slide, q, hq, e⟩ := ih
      rw [show ((l :: w).reverse.map h).prod = (w.reverse.map h).prod * h l by simp]
      exact ⟨move.mul ((moves l).mono (subset_iUnion C l)), slide.mul (untwisted l), _, (drags l).trans hq,
        by rw [m'.hol_trans, reads, e]; rfl⟩
  refine ⟨fun a => ((word a).reverse.map h).prod, ⋃ l, C l,
    EffectiveMap.list_prod (.of_finite fun l => (moves l).isSemilinear) (by computable), isCompact_iUnion compact,
    iUnion_subset fun l x hx => ⟨(sub l hx).1.1, fun h => (sub l hx).1.2 ⟨h, (sub l hx).2.2⟩⟩, fun a => ?_⟩
  obtain ⟨move, slide, q, hq, e⟩ := product (word a)
  rw [restricts] at e
  exact ⟨move, pushes_of_drags _ finite mem hq slide (e.trans (spells a).symm)⟩

/-- **Point pushing.** An algorithm pushes finitely many rational points around given loops, one after another. -/
theorem canPush (m : Marking Ω G) (isOpen : IsOpen Ω) (finite : J.Finite) (sub : J ⊆ Ω)
    (rational : ∀ x ∈ J, IsRational x) {c : α → R 4 → G} (hc : ∀ x, IsComputableWord fun a => c a x) :
    CanPush m.toHolonomy J J c := by
  classical
  suffices ∀ S : Finset (R 4), ↑S ⊆ J → CanPush m.toHolonomy J S c by simpa using this finite.toFinset
  intro S le
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1, ∅, show EffectiveMap fun (_ : α) (x : R 4) => x by semilinear, isCompact_empty, empty_subset _,
      fun a => ⟨.one, ⟨_, .one _, by simp, fun _ _ => rfl⟩, fun _ _ _ _ => .one⟩⟩
  | insert b S new ih =>
    rw [Finset.coe_insert] at le ⊢
    have hb := le (.inl rfl)
    obtain ⟨h, C, effective, compact, inside, pushes⟩ := ih fun _ hx => le (.inr hx)
    obtain ⟨k, C', effective', compact', inside', pushes'⟩ :=
      canPush_point m isOpen finite (sub hb) (rational b hb) (hc b)
    refine ⟨fun a => k a * h a, C' ∪ C, show EffectiveMap fun a x => k a (h a x) by semilinear, compact'.union compact,
      union_subset inside' inside, fun a => ?_⟩
    obtain ⟨move, ⟨τ, tracks, reads, still⟩, slide⟩ := pushes a
    obtain ⟨move', ⟨τ', tracks', reads', still'⟩, slide'⟩ := pushes' a
    have fixed {x} (hx : x ∈ J) : h a x = x := move.apply_eq fun mem => (inside mem).2 hx
    refine ⟨(move'.mono subset_union_left).mul (move.mono subset_union_right),
      ⟨_, tracks'.mul tracks, fun x hx => ?_, fun x hx => ?_⟩, fun Ω' hΩ' sub dies =>
      (slide' Ω' hΩ' sub fun x hx => dies x (.inl hx)).mul (slide Ω' hΩ' sub fun x hx => dies x (.inr hx))⟩
    · rw [fixed (le hx)]
      rcases hx with rfl | hx
      · rw [still x ⟨hb, new⟩, reads' x rfl, one_mul]
      · rw [reads x hx, still' x ⟨le (.inr hx), fun e => new (Eq.subst (motive := (· ∈ S)) e hx)⟩, mul_one]
    · rw [fixed hx.1, still x ⟨hx.1, fun h => hx.2 (.inr h)⟩, still' x ⟨hx.1, fun h => hx.2 (.inl h)⟩, mul_one]

end FourSphere.Sliding
