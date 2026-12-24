import MappingClasses.Arcs.Crossings

/-!
# An arc system has no more arcs than the triangulation

The lifts of an arc system cut the plane into regions. Two sides of a region that meet at a cusp form a *corner*, and
each oriented arc of a finite system is the first side of a corner on its left. The three cusps of a corner have a
median triangle in the Farey tessellation (`exists_median`), and different corners have different median triangles, if
these are taken with the order of their vertices. So there are at most as many oriented arcs as oriented edges. This
replaces the usual count with the Euler characteristic. It follows that every arc system is finite, and that a chord
crosses finitely many of its lifts.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- The chord `q r` follows the chord `p q` around the region of `E` on their left. -/
structure IsCorner (E : Set Chord) (p q r : Cusp) : Prop where
  first : (p, q) ∈ E
  second : (q, r) ∈ E
  ccw : Ccw p q r
  empty : ∀ {z}, (q, z) ∈ E → ¬ Ccw r z p

/-- The chord from `x` to `y` crosses no chord of `E`. -/
def Misses (E : Set Chord) (x y : Cusp) : Prop := ∀ {u v}, (u, v) ∈ E → ¬ Linked x y u v

/-- `b c` is the first chord of `E` that the chord from `x` to `y` crosses, and `b` is its end on the right. -/
structure IsFirstCrossed (E : Set Chord) (x y b c : Cusp) : Prop where
  mem : (b, c) ∈ E
  right : Ccw x b y
  left : Ccw y c x
  misses_right : Misses E x b
  misses_left : Misses E x c

variable {T T' : Triangulation} {a : Chord} {A B E : Set Chord} {p q r r' x y b c b' c' : Cusp} {γ : Perm Cusp}

theorem IsCorner.unique (h : IsCorner E p q r) (h' : IsCorner E p q r') : r = r' := by
  by_picture [h.ccw, h'.ccw, h.empty h'.second, h'.empty h.second]

theorem IsFirstCrossed.unique (h : IsFirstCrossed E x y b c) (h' : IsFirstCrossed E x y b' c') : b = b' ∧ c = c' := by
  by_picture [h.right, h.left, h'.right, h'.left, h.misses_right h'.mem, h.misses_left h'.mem, h'.misses_right h.mem,
    h'.misses_left h.mem]

theorem Misses.symm (h : Misses E x y) : Misses E y x := fun mem linked => h mem linked.swap_left

theorem Misses.deck (h : Misses E x y) (hE : T.IsLiftedSystem E) (hγ : γ ∈ T.deck) : Misses E (γ x) (γ y) :=
  fun mem linked => h (hE.apply_mem (inv_mem hγ) mem) (by simpa using (IsLift.of_mem hγ).inv.linked_iff.2 linked)

theorem IsCorner.deck (h : IsCorner E p q r) (hE : T.IsLiftedSystem E) (hγ : γ ∈ T.deck) :
    IsCorner E (γ p) (γ q) (γ r) where
  first := hE.apply_mem hγ h.first
  second := hE.apply_mem hγ h.second
  ccw := (IsLift.of_mem hγ).ccw h.ccw
  empty {z} mem inside := h.empty (z := γ⁻¹ z) (by simpa using hE.apply_mem (inv_mem hγ) mem)
    (by simpa using (IsLift.of_mem hγ).inv.ccw inside)

/-- A finite set has a last member in any strict order. -/
private theorem exists_last {α : Type*} {s : Set α} (finite : s.Finite) (nonempty : s.Nonempty) (lt : α → α → Prop)
    (irrefl : ∀ a, ¬ lt a a) (trans : ∀ {a b c}, lt a b → lt b c → lt a c) : ∃ a ∈ s, ∀ b ∈ s, ¬ lt a b := by
  have : IsStrictOrder α lt := { irrefl, trans := @trans }
  let := partialOrderOfSO lt
  exact (finite.exists_maximal nonempty).imp fun _ last => ⟨last.prop, fun _ => last.not_gt⟩

namespace Triangulation

private theorem exists_isCorner_of_finite (h : T.IsLiftedSystem E) (finite : ∀ x y, {w ∈ E | Linked x y w.1 w.2}.Finite)
    (mem : (p, q) ∈ E) : ∃ r, IsCorner E p q r := by
  -- The chord has a copy one full turn before it. Of the finitely many chords from there on, take the last.
  have before : Ccw q ((T.loop q ^ (-1 : ℤ)) p) p := (ccw_zpow_loop_iff (j := 0) (h.ne mem)).2 (by decide)
  have copy := T.zpow_loop_apply_self q (-1) ▸ h.apply_mem (zpow_mem (T.loop_mem q) (-1)) (h.swap_mem mem)
  obtain ⟨t, ht⟩ := exists_ccw before.ne₁₂
  have few : {z | (q, z) ∈ E ∧ Ccw t z p}.Finite := ((finite t p).image Prod.snd).subset fun z hz =>
    ⟨(q, z), ⟨hz.1, show Linked t p q z by by_picture [before, ht, hz.2]⟩, rfl⟩
  obtain ⟨r, hr, last⟩ := exists_last few ⟨_, copy, by by_picture [before, ht]⟩ (Ccw q) (by simp) Ccw.trans
  have order := ht.trans before
  exact ⟨r, mem, hr.1, by by_picture [order, hr.2], fun hz inside =>
    last _ ⟨hz, by by_picture [hr.2, inside]⟩ (by by_picture [order, hr.2, inside])⟩

/-- Each of the three cusps lies at a corner of the triangle `x y z` or beyond the side that begins there. -/
private def HasMedian (p q r x y z : Cusp) : Prop :=
  Ccw x y z ∧ (p = x ∨ Ccw x p y) ∧ (q = y ∨ Ccw y q z) ∧ (r = z ∨ Ccw z r x)

/-- Two corners with the same median triangle have the same first side. -/
private theorem eq_of_hasMedian {p' q' z : Cusp} (h : T.IsLiftedSystem E) (k : IsCorner E p q r)
    (k' : IsCorner E p' q' r') (m : HasMedian p q r x y z) (m' : HasMedian p' q' r' x y z) : p = p' ∧ q = q' := by
  have second {p q r p' q' r'} (k : IsCorner E p q r) (k' : IsCorner E p' q' r') (m : HasMedian p q r x y z)
      (m' : HasMedian p' q' r' x y z) : ¬ Ccw x q q' := by
    by_picture [m.1, m.2.2.1, m'.2.2.1, m'.2.1, m.2.2.2, h.not_linked k'.first k.second]
  obtain rfl : q = q' := by by_picture [m.1, m.2.2.1, m'.2.2.1, second k k' m m', second k' k m' m]
  have first {p r p' r'} (k : IsCorner E p q r) (k' : IsCorner E p' q r') (m : HasMedian p q r x y z)
      (m' : HasMedian p' q r' x y z) : ¬ Ccw z p p' := by
    by_picture [m.1, m.2.1, m'.2.1, m'.2.2.2, k'.empty (h.swap_mem k.first)]
  exact ⟨by by_picture [m.1, m.2.1, m'.2.1, first k k' m m', first k' k m' m], rfl⟩

/-- **An arc system has at most as many oriented arcs as the triangulation has oriented edges.** -/
theorem IsArcSystem.card_le (h : T.IsArcSystem A) {ι : Type*} (s : Finset ι) (a : ι → Chord) (mem : ∀ i ∈ s, a i ∈ A)
    (distinct : ∀ i ∈ s, ∀ j ∈ s, T.SameArc (a i) (a j) → i = j) : s.card ≤ T.size := by
  have lifted := (h.mono (Set.image_subset_iff.2 mem : a '' s ⊆ A)).lifted
  choose r corner using fun i : s => exists_isCorner_of_finite lifted (finite_arcs_linked (s.finite_toSet.image a))
    (p := (a i).1) (q := (a i).2) (subset_arcs ⟨i, i.2, rfl⟩)
  choose x y z triangle median using fun i => exists_median (corner i).ccw
  suffices Function.Injective fun i => T.under (x i) (y i) by simpa using Fintype.card_le_of_injective _ this
  intro i j (same : T.under _ _ = T.under _ _)
  obtain ⟨γ, hγ, hx, hy⟩ := (T.over_under (triangle i).farey).exists_deck (same ▸ T.over_under (triangle j).farey)
  have hz : γ (z i) = z j := (hx ▸ hy ▸ (triangle i).map (deck_le_modular hγ)).unique (triangle j)
  refine Subtype.ext (distinct i i.2 j j.2 ⟨γ, hγ,
    eq_of_hasMedian lifted ((corner i).deck lifted hγ) (corner j) ⟨(triangle j).ccw, ?_⟩ ⟨(triangle j).ccw, median j⟩⟩)
  simpa only [← hx, ← hy, ← hz, ccw_apply_iff hγ, γ.injective.eq_iff] using median i

/-- Among more than `T.size` arcs of a system, two are the same. -/
theorem IsArcSystem.exists_sameArc (h : T.IsArcSystem A) (a : ℕ → Chord) (mem : ∀ i ≤ T.size, a i ∈ A) :
    ∃ i j, i < j ∧ j ≤ T.size ∧ T.SameArc (a i) (a j) := by
  by_contra! none
  have le {i} (hi : i ∈ Finset.range (T.size + 1)) : i ≤ T.size := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  have := h.card_le (Finset.range (T.size + 1)) a (fun i hi => mem i (le hi)) fun i hi j hj same =>
    le_antisymm (not_lt.1 fun lt => none j i lt (le hi) same.symm) (not_lt.1 fun lt => none i j lt (le hj) same)
  simp at this

/-- An arc system has a short list of representatives. -/
theorem IsArcSystem.exists_representatives (h : T.IsArcSystem A) : ∃ s : Finset Chord, s.card ≤ T.size ∧ ↑s ⊆ A ∧
    (∀ a ∈ s, ∀ b ∈ s, T.SameArc a b → a = b) ∧ ∀ a ∈ A, ∃ b ∈ s, T.SameArc a b := by
  obtain ⟨s, sub, onto⟩ := A.exists_subset_bijOn (MulAction.orbit T.deck)
  have distinct (a) (ha : a ∈ s) (b) (hb : b ∈ s) : T.SameArc a b → a = b := onto.injOn ha hb ∘ orbit_eq_iff_sameArc.2
  have few (t : Finset Chord) (le : ↑t ⊆ s) : t.card ≤ T.size :=
    h.card_le t id (fun _ ha => sub (le ha)) fun a ha b hb => distinct a (le ha) b (le hb)
  lift s to Finset Chord using Set.not_infinite.1 fun many =>
    let ⟨t, le, card⟩ := many.exists_subset_card_eq (T.size + 1)
    (few t le).not_gt (by omega)
  exact ⟨s, few s le_rfl, sub, distinct,
    fun a ha => (onto.surjOn ⟨a, ha, rfl⟩).imp fun _ => .imp_right (orbit_eq_iff_sameArc.1 ·.symm)⟩

/-- The oriented arcs of a system can be given distinct oriented edges as their names. -/
theorem IsArcSystem.exists_label (h : T.IsArcSystem A) :
    ∃ label : Chord → Fin T.size, ∀ a ∈ A, ∀ b ∈ A, label a = label b ↔ T.SameArc a b := by
  classical
  obtain ⟨s, le, -, distinct, all⟩ := h.exists_representatives
  choose rep mem same using all
  obtain ⟨name⟩ : Nonempty (s ↪ Fin T.size) := Function.Embedding.nonempty_of_card_le (by simpa using le)
  refine ⟨fun a => if ha : a ∈ A then name ⟨_, mem a ha⟩ else ⟨0, T.size_pos⟩, fun a ha b hb => ?_⟩
  simp only [dite_eq_left ha, dite_eq_left hb, name.injective.eq_iff, Subtype.mk.injEq]
  exact ⟨fun eq => (same a ha).trans (eq ▸ (same b hb).symm),
    fun k => distinct _ (mem a ha) _ (mem b hb) ((same a ha).symm.trans (k.trans (same b hb)))⟩

/-- The number of oriented arcs that have a lift in `A`. -/
def arcCount (T : Triangulation) (A : Set Chord) : ℕ := (MulAction.orbit T.deck '' A).ncard

private theorem finite_orbits (h : T.IsArcSystem A) :
    (MulAction.orbit T.deck '' A).Finite ∧ T.arcCount A ≤ T.size := by
  obtain ⟨s, le, sub, -, all⟩ := h.exists_representatives
  have : MulAction.orbit T.deck '' A = MulAction.orbit T.deck '' (s : Set Chord) := by
    refine Set.Subset.antisymm (Set.image_subset_iff.2 fun a ha => ?_) (Set.image_mono sub)
    obtain ⟨b, hb, same⟩ := all a ha
    exact ⟨b, hb, orbit_eq_iff_sameArc.2 same.symm⟩
  rw [arcCount, this]
  exact ⟨s.finite_toSet.image _, (Set.ncard_image_le s.finite_toSet).trans (by simpa using le)⟩

theorem IsArcSystem.arcCount_le (h : T.IsArcSystem A) : T.arcCount A ≤ T.size := (finite_orbits h).2

/-- A new arc raises the count, so a system can be enlarged at most `T.size` times. -/
theorem IsArcSystem.arcCount_lt (h : T.IsArcSystem B) (sub : A ⊆ B) (mem : a ∈ B) (new : ∀ b ∈ A, ¬ T.SameArc b a) :
    T.arcCount A < T.arcCount B := by
  refine Set.ncard_lt_ncard ⟨Set.image_mono sub, fun back => ?_⟩ (finite_orbits h).1
  obtain ⟨b, hb, eq⟩ := back ⟨a, mem, rfl⟩
  exact new b hb (orbit_eq_iff_sameArc.1 eq)

/-- Any chord crosses only finitely many lifts of an arc system. -/
theorem IsLiftedSystem.finite_linked (h : T.IsLiftedSystem E) (x y : Cusp) : {w ∈ E | Linked x y w.1 w.2}.Finite := by
  obtain ⟨s, -, -, -, all⟩ := h.isArcSystem.exists_representatives
  refine (T.finite_arcs_linked s.finite_toSet x y).subset fun w hw => ⟨?_, hw.2⟩
  obtain ⟨b, hb, same⟩ := all w hw.1
  exact ⟨b, hb, .inl same.symm⟩

/-- Every chord of a system is followed by another around the region on its left. -/
theorem IsLiftedSystem.exists_isCorner (h : T.IsLiftedSystem E) (mem : (p, q) ∈ E) : ∃ r, IsCorner E p q r :=
  exists_isCorner_of_finite h h.finite_linked mem

/-- A chord that crosses the system has a first crossing. -/
theorem IsLiftedSystem.exists_isFirstCrossed (h : T.IsLiftedSystem E) (crosses : ¬ Misses E x y) :
    ∃ b c, IsFirstCrossed E x y b c := by
  let S : Set Chord := {w ∈ E | Ccw x w.1 y ∧ Ccw y w.2 x}
  have finite : S.Finite := (h.finite_linked x y).subset fun w hw => ⟨hw.1, .inl hw.2⟩
  have nonempty : S.Nonempty := by
    by_contra none
    exact crosses fun mem linked => none (linked.elim (fun k => ⟨_, mem, k⟩) fun k => ⟨_, h.swap_mem mem, k⟩)
  -- Take a crossing chord that no other encloses.
  obtain ⟨⟨b, c⟩, ⟨mem, (right : Ccw x b y), (left : Ccw y c x)⟩, first⟩ := exists_last finite nonempty
    (fun w w' => Ccw x w'.1 w.1 ∨ w'.1 = w.1 ∧ Ccw x w.2 w'.2) (by simp) fun h₁ h₂ => by by_picture [h₁, h₂]
  have misses {u v} (hw : (u, v) ∈ E) : ¬ Linked x b u v ∧ ¬ Linked x c u v := by
    have h₁ : Ccw x u y ∧ Ccw y v x → ¬ (Ccw x u b ∨ u = b ∧ Ccw x c v) := fun k => first (u, v) ⟨hw, k⟩
    have h₂ : Ccw x v y ∧ Ccw y u x → ¬ (Ccw x v b ∨ v = b ∧ Ccw x c u) := fun k => first (v, u) ⟨h.swap_mem hw, k⟩
    by_picture [right, left, h₁, h₂, h.not_linked mem hw]
  exact ⟨b, c, mem, right, left, fun hw => (misses hw).1, fun hw => (misses hw).2⟩

end Triangulation

end MappingClasses
