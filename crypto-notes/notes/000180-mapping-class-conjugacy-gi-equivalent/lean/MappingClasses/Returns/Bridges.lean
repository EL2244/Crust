import MappingClasses.Returns.Spirals

/-!
# Closing up a segment of a simple arc

Go out along `s` to a crossing, follow `r` to a later crossing, and come back along `s`. We call this path a *bridge*,
its two parts along `s` its *legs*, and its ends its *feet*. If the middle part crosses neither leg, then the bridge is
a simple arc (`IsNextNearer.isArc`). Only `Ostrowski` needs this.

The claim is plain in a drawing. To see it from the cyclic order alone, we compare two lifts of the bridge. If some lift
of `s` crosses both middle parts, then the feet come in the same order on either side of it. If none does, then the feet
can be slid to the ends of the two lifts of `r`.
-/

noncomputable section

namespace MappingClasses

open Equiv

section
variable {α : Type*} [LinearOrder α] {c d x y : α}

/-- A chord from `p` to `r` that crosses first the chord `a a'` and then the chord `b b'`. The feet are `a` and `b`. -/
structure Bridge (α : Type*) [LinearOrder α] where
  (p r a a' b b' : α)
  cross : Linked p r b b'
  order : Shields p a a' b b'

namespace Bridge

/-- Going round the circle from `c`, one reaches `x` no later than `y`. -/
def NoLater (c x y : α) : Prop := x = c ∨ x = y ∨ Ccw c x y

/-- Going round the circle from `c`, one reaches `z` between `x` and `y`. -/
def Amid (c x y z : α) : Prop := NoLater c x z ∧ NoLater c z y ∨ NoLater c y z ∧ NoLater c z x

variable {B C : Bridge α}

theorem cross_first (B : Bridge α) : Linked B.p B.r B.a B.a' := B.order.linked B.cross

/-- The same bridge in the other direction. -/
abbrev rev (B : Bridge α) : Bridge α :=
  ⟨B.r, B.p, B.b, B.b', B.a, B.a', B.cross_first.swap_left, B.order.reverse B.cross⟩

/-- The chord from `c` to `d` crosses the middle part of the bridge. -/
structure Spans (B : Bridge α) (c d : α) : Prop where
  cross : Linked B.p B.r c d
  after : Shields B.p B.a B.a' c d
  before : Shields B.r B.b B.b' c d

theorem Spans.rev (h : B.Spans c d) : B.rev.Spans c d := ⟨h.cross.swap_left, h.before, h.after⟩

theorem spans_leg (B : Bridge α) : B.Spans B.a B.a' := ⟨B.cross_first, .refl, B.rev.order⟩

/-- The two middle parts are disjoint, as are the first legs, and that of `B` stops short of the middle of `C`. -/
structure Clears (B C : Bridge α) : Prop where
  apart : ¬ Linked B.p B.r C.p C.r
  distinct : ¬ (B.p = C.p ∧ B.r = C.r)
  legs : ¬ Linked B.a B.a' C.a C.a'
  below : C.Spans B.a B.a' → Shields B.a B.p B.r C.p C.r

/-- The same holds for all four legs. -/
def Disjoint (B C : Bridge α) : Prop :=
  ∀ B', B' = B ∨ B' = B.rev → ∀ C', C' = C ∨ C' = C.rev → Clears B' C' ∧ Clears C' B'

theorem Disjoint.clears (h : Disjoint B C) : Clears B C := (h B (.inl rfl) C (.inl rfl)).1

theorem Disjoint.symm (h : Disjoint B C) : Disjoint C B := fun _ hC _ hB => (h _ hB _ hC).symm

theorem Disjoint.rev (h : Disjoint B C) : Disjoint B.rev C := fun _ hB => h _ hB.symm

theorem Disjoint.rev_right (h : Disjoint B C) : Disjoint B C.rev := h.symm.rev.symm

/-! ## Two bridges over one chord -/

theorem Spans.leg (h : B.Spans c d) (side : Ccw c B.p d) :
    NoLater c B.a d ∧ NoLater c B.a' d ∧ Amid c B.a B.a' B.p ∧ B.a ≠ B.p ∧ B.a' ≠ B.p := by
  by_picture [side, h.cross, B.cross_first, h.after]

/-- A bridge spans every chord that lies between its first leg and a chord that it spans. -/
theorem Spans.of_amid (h : B.Spans c d) (side : Ccw c B.p d) (hx : NoLater c x d) (hy : NoLater c y d)
    (ha : Amid c x y B.a) (ha' : Amid c x y B.a') : B.Spans x y := by
  have far : Ccw c d B.r := by by_picture [side, h.cross]
  have behind {z} (hz : Amid c x y z) : z = x ∨ z = y ∨ Linked B.r z x y := by by_picture [far, hx, hy, hz]
  have shields : Shields B.r x y B.a B.a' := ⟨behind ha, behind ha'⟩
  exact ⟨(shields.linked B.cross_first.swap_left).swap_left, shields.reverse B.cross_first.swap_left,
    h.before.trans (by by_picture [far, hx, hy])⟩

/-- The first feet come in the order in which the bridges cross the chord. -/
theorem Disjoint.noLater (h : Disjoint B C) (hB : B.Spans c d) (hC : C.Spans c d) (sideB : Ccw c B.p d)
    (sideC : Ccw c C.p d) (order : Shields c B.p B.r C.p C.r) : NoLater c B.a C.a := by
  obtain ⟨b₁, b₂, b₃⟩ := hB.leg sideB
  obtain ⟨c₁, c₂, c₃⟩ := hC.leg sideC
  have same_side {B C : Bridge α} (h : Disjoint B C) {x y} (hx : Shields x B.p B.r C.p C.r)
      (hy : Shields y B.p B.r C.p C.r) : ¬ Linked x y B.p B.r := fun l => by
    by_picture [l, hx, hy, C.cross.ne_left, h.clears.distinct, h.rev.clears.distinct]
  have starts : NoLater c B.p C.p := by by_picture [sideB, hB.cross, sideC, order.1]
  obtain nested | nested | done : Amid c B.a B.a' C.a ∧ Amid c B.a B.a' C.a' ∨
      Amid c C.a C.a' B.a ∧ Amid c C.a C.a' B.a' ∨ NoLater c B.a C.a := by
    by_picture [starts, b₃, c₃, h.clears.legs]
  · have := same_side h order (h.clears.below (hC.of_amid sideC b₁ b₂ nested.1 nested.2))
    by_picture [sideB, hB.cross, b₁, this, b₃, nested.1]
  · have := same_side h.symm (order.reverse hC.cross.symm)
      (h.symm.clears.below (hB.of_amid sideB c₁ c₂ nested.1 nested.2))
    by_picture [sideC, hC.cross, c₁, this, c₃, nested.1]
  · exact done

/-- If one chord crosses the middle parts of two disjoint bridges, then their feet are not linked. -/
theorem Disjoint.not_linked_of_spans (h : Disjoint B C) (hB : B.Spans c d) (hC : C.Spans c d) :
    ¬ Linked B.a B.b C.a C.b := by
  wlog sideB : Ccw c B.p d generalizing B
  · exact fun l => this h.rev hB.rev (by by_picture [hB.cross, sideB]) l.swap_left
  wlog sideC : Ccw c C.p d generalizing C
  · exact fun l => this hC.rev h.rev_right (by by_picture [hC.cross, sideC]) l.swap_right
  have key {B C : Bridge α} (h : Disjoint B C) (hB : B.Spans c d) (hC : C.Spans c d) (sideB : Ccw c B.p d)
      (sideC : Ccw c C.p d) (order : Shields c B.p B.r C.p C.r) : ¬ Linked B.a B.b C.a C.b := by
    have flip {B : Bridge α} (h : B.Spans c d) : B.rev.Spans d c :=
      ⟨h.cross.swap_left.swap_right, And.symm h.before, And.symm h.after⟩
    have farB : Ccw d B.r c := by by_picture [sideB, hB.cross]
    have farC : Ccw d C.r c := by by_picture [sideC, hC.cross]
    have order' : Shields d C.r C.p B.r B.p := (order.reverse hC.cross.symm).swap.symm
    by_picture [sideB.ne₁₃, (hC.leg sideC).1, h.noLater hB hC sideB sideC order, ((flip hB).leg farB).1,
      h.rev.rev_right.symm.noLater (flip hC) (flip hB) farC farB order']
  obtain order | order := shields_total hB.cross.symm hC.cross.symm h.clears.apart
  exacts [key h hB hC sideB sideC order, fun l => key h.symm hC hB sideC sideB order l.symm]

/-! ## Two bridges over no common chord -/

/-- If the feet are linked, then no leg of `C` lies on the outer side of the first leg of `B`. -/
theorem Disjoint.not_shields (h : Disjoint B C) (l : Linked B.a B.b C.a C.b) :
    ¬ Shields B.r B.a B.a' C.a C.a' := fun inside => by
  have out : Linked B.p C.b B.a B.a' := by by_picture [B.cross_first, B.order.1, inside.1, l]
  have far : Shields B.p B.a B.a' C.b C.b' := by by_picture [out, h.rev_right.clears.legs]
  have near : Shields C.b B.a B.a' C.a C.a' := inside.move B.cross_first.swap_left out.swap_left
  have back : Linked C.b C.p C.a C.a' := by by_picture [out, near, C.order.1]
  have far' := far.move out (near.linked back).swap_left
  exact h.not_linked_of_spans B.spans_leg ⟨far'.linked C.cross, near.reverse back, far'.reverse C.cross⟩ l

/-- The feet of two disjoint bridges are not linked. -/
theorem Disjoint.not_linked (h : Disjoint B C) : ¬ Linked B.a B.b C.a C.b := fun l => by
  let Past (B : Bridge α) (z : α) : Prop := z = B.a ∨ z = B.a' ∨ Linked B.p z B.a B.a'
  have legs {B C : Bridge α} (h : Disjoint B C) (l : Linked B.a B.b C.a C.b) :
      Shields B.p B.a B.a' C.a C.a' ∧ (Linked B.p C.a B.a B.a' ∨ Linked B.p C.a' B.a B.a') := by
    by_picture [B.cross_first, h.not_shields l, h.clears.legs]
  have past {B C : Bridge α} (h : Disjoint B C) (l : Linked B.a B.b C.a C.b) : Past B C.a ∧ Past B C.p :=
    ⟨(legs h l).1.1, .inr (.inr (by by_picture [legs h l, legs h.symm l.symm]))⟩
  have slide {B : Bridge α} {x y z} (l : Linked B.a x y z) (hx : Past B x) (hy : Past B y) (hz : Past B z) :
      Linked B.p x y z := by
    simp only [Past] at hx hy hz
    by_picture [l, hx, hy, hz]
  -- Slide the four feet, one after another, to the ends of the two long chords, which do not cross.
  have l₁ := slide l B.order.1 (past h l).1 (past h.rev_right l.swap_right).1
  have l₂ := slide (B := B.rev) l₁.swap_left (.inr (.inr B.cross.swap_left)) (past h.rev l.swap_left).1
    (past h.rev.rev_right l.swap_left.swap_right).1
  have l₃ := slide (B := C) l₂.swap_left.symm C.order.1 (past h.symm l.symm).2 (past h.rev.symm l.swap_left.symm).2
  have l₄ := slide (B := C.rev) l₃.swap_left (.inr (.inr C.cross.swap_left)) (past h.symm.rev l.symm.swap_left).2
    (past h.rev.symm.rev l.swap_left.symm.swap_left).2
  exact h.clears.apart l₄.swap_left.symm

end Bridge

end

open Triangulation

variable {T : Triangulation} {p r s : Cusp} {v w : Perm Cusp}

/-- **The bridge from a crossing to the next nearer one is a simple arc.** -/
theorem Triangulation.IsNextNearer.isArc (h : T.IsNextNearer p r s v w) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s)) :
    T.IsArc (v p, w p) := by
  refine ⟨fun e => h.later.ne (by rw [eq_of_mem_meets hr h.left h.right e]),
    fun x hx (l : Linked (v p) (w p) _ _) => ?_⟩
  let bridge (g : Perm Cusp) (hg : g ∈ T.deck) : Bridge Cusp :=
    ⟨g p, g r, g (v p), g (v s), g (w p), g (w s), (preservesOrder_of_mem hg).linked h.right.2,
      (preservesOrder_of_mem hg).shields_iff.2 ((time_le_time hs h.left h.right).1 h.later.le)⟩
  have clears {f g} (hf : f ∈ T.deck) (hg : g ∈ T.deck) (l : Linked (f (v p)) (f (w p)) (g (v p)) (g (w p))) {B C}
      (hB : B = bridge f hf ∨ B = (bridge f hf).rev) (hC : C = bridge g hg ∨ C = (bridge g hg).rev) : B.Clears C := by
    have apart : ¬ Linked (f p) (f r) (g p) (g r) := (hr.apart.congr (sameArc_smul hf _) (sameArc_smul hg _)).not_linked
    have distinct : ¬ (f p = g p ∧ f r = g r ∨ f p = g r ∧ f r = g p) := fun e => by
      obtain rfl := eq_of_shields (x := p) hf hg hr.ne (by by_picture [e]) (by by_picture [e])
      by_picture [l]
    have legs {y z} (hy : y ∈ T.deck) (hz : z ∈ T.deck) : ¬ Linked (f (y p)) (f (y s)) (g (z p)) (g (z s)) :=
      (hs.apart.congr (sameArc_smul (mul_mem hf hy) _) (sameArc_smul (mul_mem hg hz) _)).not_linked
    -- A lift of the middle part that passes over a leg gives a crossing between `v` and `w`.
    have below {y} (hy : y = v ∨ y = w) (spans : (bridge g hg).Spans (f (y p)) (f (y s))) :
        Shields (f (y p)) (f p) (f r) (g p) (g r) := by
      have mem : y ∈ T.meets p r s := hy.elim (· ▸ h.left) (· ▸ h.right)
      have ne : f (y p) ≠ g (v p) ∧ f (y p) ≠ g (w p) := by obtain rfl | rfl := hy <;> by_picture [l]
      obtain ⟨z, dz, rfl⟩ : ∃ z ∈ T.deck, f = g * z * y⁻¹ :=
        ⟨g⁻¹ * f * y, mul_mem (mul_mem (inv_mem hg) hf) mem.1, by simp [mul_assoc]⟩
      obtain ⟨cross, after, before⟩ := spans
      simp only [bridge, Perm.mul_apply, Perm.coe_inv, symm_apply_apply, (preservesOrder_of_mem hg).linked_iff,
        (preservesOrder_of_mem hg).shields_iff] at ne cross after before
      have hz : z ∈ T.meets p r s := ⟨dz, cross⟩
      have t₁ := ((time_le_time hs h.left hz).2 after).lt_of_ne fun e => ne.1 (by rw [eq_of_time_eq hs h.left hz e])
      have t₂ := ((time_le_time hs hz h.right).2 (before.reverse cross.swap_left)).lt_of_ne
        fun e => ne.2 (by rw [eq_of_time_eq hs hz h.right e])
      have high := le_of_not_gt fun lt => t₂.not_ge (h.first z hz t₁ lt)
      have := (time_inv_le_time_inv hr mem hz).1 (hy.elim (· ▸ high) (· ▸ h.nearer.le.trans high))
      simpa using (preservesOrder_of_mem (mul_mem hg dz)).shields_iff.2 this
    obtain rfl | rfl := hB <;> obtain rfl | rfl := hC
    exacts [⟨apart, mt .inl distinct, legs h.left.1 h.left.1, below (.inl rfl)⟩,
      ⟨mt .swap_right apart, mt .inr distinct, legs h.left.1 h.right.1, fun k => (below (.inl rfl) k.rev).symm⟩,
      ⟨mt .swap_left apart, fun e => distinct (.inr e.symm), legs h.right.1 h.left.1,
        fun k => (below (.inr rfl) k).swap⟩,
      ⟨fun k => apart k.swap_left.swap_right, fun e => distinct (.inl e.symm), legs h.right.1 h.right.1,
        fun k => (below (.inr rfl) k.rev).swap.symm⟩]
  exact Bridge.Disjoint.not_linked (B := bridge 1 (one_mem _)) (C := bridge x hx)
    (fun _ hB _ hC => ⟨clears (one_mem _) hx l hB hC, clears hx (one_mem _) l.symm hC hB⟩) l

end MappingClasses
