import MappingClasses.Returns.Chain

/-!
# Spirals of returns

Where `r` winds many times around a curve, it makes a long run of returns, each obtained from the one before by the same
deck transformation. We show that such a spiral can end only where one of the two arcs takes a new *route*, that is,
where its segment between two returns is parallel to no earlier one. An arc with a short description can do that only a
few times (`FirstOccurrences`).

The tool is that four crossings with `a⁻¹ b = c⁻¹ d` are the corners of a rectangle. Every strand that enters it leaves
through the opposite side, so opposite sides carry equally many crossings.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable (T : Triangulation) (p r s : Cusp)

/-- The position of the crossing `u` along an arc from `p`: the number of crossings with `s` that the arc has made by
then. So `T.time p r u⁻¹` is the position of the same crossing along `s`. -/
def time (u : Perm Cusp) : ℕ := T.layers p (u p) (u s)

/-- The segment of `r` from `a` to `b` is parallel to its segment from `c` to `d`. -/
structure IsRectangle (a b c d : Perm Cusp) : Prop where
  ha : a ∈ T.meets p r s
  hb : b ∈ T.meets p r s
  hc : c ∈ T.meets p r s
  hd : d ∈ T.meets p r s
  eq : a⁻¹ * b = c⁻¹ * d

/-- When `r` runs from the crossing `a` to the crossing `b`, it has taken the same route before. -/
def Repeats (a b : Perm Cusp) : Prop := ∃ c d, T.IsRectangle p r s a b c d ∧ ¬ Before p s a c ∧ ¬ Before p s b d

/-- `v` is the first crossing after `u` that is nearer than `u` to the start of `s`. -/
structure IsNextNearer (u v : Perm Cusp) : Prop where
  left : u ∈ T.meets p r s
  right : v ∈ T.meets p r s
  later : T.time p s u < T.time p s v
  nearer : T.time p r v⁻¹ < T.time p r u⁻¹
  first : ∀ z ∈ T.meets p r s, T.time p s u < T.time p s z → T.time p r z⁻¹ < T.time p r u⁻¹ →
    T.time p s v ≤ T.time p s z

variable {T p r s} {T' : Triangulation} {a b c d u v w z φ : Perm Cusp}

theorem time_le_time (hs : T.IsArc (p, s)) (hu : u ∈ T.meets p r s) (hv : v ∈ T.meets p r s) :
    T.time p s u ≤ T.time p s v ↔ Before p s u v :=
  hs.layers_le_iff (y := r) hu hv

theorem time_inv_le_time_inv (hr : T.IsArc (p, r)) (hu : u ∈ T.meets p r s) (hv : v ∈ T.meets p r s) :
    T.time p r u⁻¹ ≤ T.time p r v⁻¹ ↔ Before p r u⁻¹ v⁻¹ :=
  time_le_time hr (inv_mem_meets.2 hu) (inv_mem_meets.2 hv)

theorem eq_of_time_eq (hs : T.IsArc (p, s)) (hu : u ∈ T.meets p r s) (hv : v ∈ T.meets p r s)
    (h : T.time p s u = T.time p s v) : u = v :=
  ((time_le_time hs hu hv).1 h.le).antisymm ((time_le_time hs hv hu).1 h.ge) hu hv.1

/-- A crossing before a return is farther from the start of `s`. -/
theorem time_inv_lt (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s)) (hu : u ∈ T.meets p r s) (hv : v ∈ T.returns p r s)
    (h : T.time p s u < T.time p s v) : T.time p r v⁻¹ < T.time p r u⁻¹ :=
  lt_of_not_ge fun le =>
    h.not_ge ((time_le_time hs hv.1 hu).2 (((time_inv_le_time_inv hr hu hv.1).1 le).of_inv hr hs hv hu))

theorem exists_isLastShared {y : Cusp} (hr : T.IsArc (p, r)) (hv : v ∈ T.meets p r s) (shared : v ∈ T.meets p y s) :
    ∃ u, T.IsLastShared p r s y u := by
  obtain ⟨u, hu, least⟩ := Set.exists_min_image (T.meets p r s ∩ T.meets p y s) (T.time p r ·⁻¹)
    ((finite_meets T p r s).inter_of_left _) ⟨v, hv, shared⟩
  exact ⟨u, hu.1, hu.2, fun w hw hw' => (time_inv_le_time_inv hr hu.1 hw).1 (least w ⟨hw, hw'⟩)⟩

/-! ## Rectangles -/

namespace IsRectangle

theorem symm (h : T.IsRectangle p r s a b c d) : T.IsRectangle p r s c d a b := ⟨h.hc, h.hd, h.ha, h.hb, h.eq.symm⟩

/-- The same rectangle, seen from `s`. -/
theorem inv (h : T.IsRectangle p r s a b c d) : T.IsRectangle p s r a⁻¹ c⁻¹ b⁻¹ d⁻¹ :=
  ⟨inv_mem_meets.2 h.ha, inv_mem_meets.2 h.hc, inv_mem_meets.2 h.hb, inv_mem_meets.2 h.hd, by
    simp [inv_mul_eq_iff_eq_mul.1 h.eq, mul_assoc]⟩

/-- The second segment lies on another lift of `r`, which crosses the same two lifts of `s` as the first. -/
theorem exists_lift (h : T.IsRectangle p r s a b c d) :
    ∃ x ∈ T.deck, a = x * c ∧ b = x * d ∧ Linked (x p) (x r) (a p) (a s) ∧ Linked (x p) (x r) (b p) (b s) := by
  have mem := mul_mem h.ha.1 (inv_mem h.hc.1)
  obtain rfl := inv_mul_eq_iff_eq_mul.1 h.eq
  exact ⟨a * c⁻¹, mem, by simp, (mul_assoc ..).symm, by simpa using (preservesOrder_of_mem mem).linked h.hc.2,
    (preservesOrder_of_mem mem).linked h.hd.2⟩

/-- Opposite sides are equally long, whether `r` runs along them in the same direction or in opposite ones. -/
theorem time_add_time (h : T.IsRectangle p r s a b c d) (hs : T.IsArc (p, s)) :
    ((Rises p r s a ↔ Rises p r s c) → T.time p s b + T.time p s c = T.time p s a + T.time p s d) ∧
    (¬ (Rises p r s a ↔ Rises p r s c) → T.time p s b + T.time p s d = T.time p s a + T.time p s c) := by
  obtain ⟨x, hx, ea, eb, la, lb⟩ := h.exists_lift
  have tc : T.time p s c = T.layers (x p) (a p) (a s) := ea ▸ (layers_apply hx).symm
  have td : T.time p s d = T.layers (x p) (b p) (b s) := eb ▸ (layers_apply hx).symm
  have direction : Rises p r s c ↔ Ccw (x p) (a p) (x r) ∧ Ccw (x p) (x r) (a s) := by
    simp [Rises, ea, (preservesOrder_of_mem hx).ccw_iff]
  have across {y y' z z' : Cusp} (hy : Linked y y' (a p) (a s)) (hy' : Linked y y' (b p) (b s))
      (hz : Linked z z' (a p) (a s)) (hz' : Linked z z' (b p) (b s)) (l : Linked y z (a p) (a s)) :
      T.layers y (b p) (b s) + T.layers z (b p) (b s) = T.layers y (a p) (a s) + T.layers z (a p) (a s) := by
    have arc : T.IsArc (a p, a s) := hs.congr (sameArc_smul h.ha.1 _)
    simpa using arc.layers_add_layers_eq (mul_mem h.hb.1 (inv_mem h.ha.1)) l hy (by simpa using hy') hz
      (by simpa using hz')
  rw [direction, tc, td, time, time]
  refine ⟨fun same => ?_, fun opposite => across h.ha.2 h.hb.2 la lb (by by_picture [h.ha.2, la, opposite])⟩
  have := across h.ha.2 h.hb.2 la.swap_left lb.swap_left (by by_picture [h.ha.2, la, same])
  have := across la lb la.swap_left lb.swap_left la
  omega

/-- If the two strands make their two crossings in the same direction, they keep their distance and their order. -/
theorem time_inv_add_time_inv (h : T.IsRectangle p r s a b c d) (hr : T.IsArc (p, r))
    (same : Rises p r s a ↔ Rises p r s b) : T.time p r c⁻¹ + T.time p r b⁻¹ = T.time p r a⁻¹ + T.time p r d⁻¹ :=
  (h.inv.time_add_time hr).1 (by rw [rises_inv_iff h.ha, rises_inv_iff h.hb, same])

/-- Conversely, two strands that keep their order make their two crossings in the same direction. -/
theorem rises_iff (h : T.IsRectangle p r s a b c d) (hr : T.IsArc (p, r)) (first : T.time p r a⁻¹ < T.time p r c⁻¹)
    (second : T.time p r b⁻¹ < T.time p r d⁻¹) : Rises p r s a ↔ Rises p r s b := by
  by_contra opposite
  have := (h.inv.time_add_time hr).2 (by rwa [rises_inv_iff h.ha, rises_inv_iff h.hb, not_iff_not])
  omega

/-- A lift of `s` that crosses one side crosses the opposite side too. -/
theorem cut (h : T.IsRectangle p r s a b c d) (hs : T.IsArc (p, s)) (hz : z ∈ T.meets p r s)
    (after : T.time p s a ≤ T.time p s z) (before : T.time p s z ≤ T.time p s b) :
    T.IsRectangle p r s a z c (c * a⁻¹ * z) := by
  refine ⟨h.ha, hz, h.hc, ⟨mul_mem (mul_mem h.hc.1 (inv_mem h.ha.1)) hz.1, ?_⟩, by simp [mul_assoc]⟩
  obtain ⟨x, hx, ea, -, la, lb⟩ := h.exists_lift
  rw [← (preservesOrder_of_mem hx).linked_iff]
  simpa [ea] using
    Shields.linked_middle ((time_le_time hs h.ha hz).1 after) ((time_le_time hs hz h.hb).1 before) h.hb.2 la lb

end IsRectangle

theorem Repeats.conj (h : T.Repeats p r s a b) (hφ : IsLift T T' φ) :
    T'.Repeats (φ p) (φ r) (φ s) (φ * a * φ⁻¹) (φ * b * φ⁻¹) := by
  obtain ⟨c, d, h, early, early'⟩ := h
  refine ⟨φ * c * φ⁻¹, φ * d * φ⁻¹, ⟨hφ.conj_mem_meets.2 h.ha, hφ.conj_mem_meets.2 h.hb, hφ.conj_mem_meets.2 h.hc,
    hφ.conj_mem_meets.2 h.hd, ?_⟩, mt hφ.before_conj.1 early, mt hφ.before_conj.1 early'⟩
  simp [inv_mul_eq_iff_eq_mul.1 h.eq, mul_assoc]

/-- **A spiral goes on** if some strand beyond `u` takes the same route as the strand from `v` to `w`. -/
theorem IsNextNearer.step_eq (h : T.IsNextNearer p r s u v) (h' : T.IsNextNearer p r s v w) (hr : T.IsArc (p, r))
    (hs : T.IsArc (p, s)) (uv : Rises p r s u ↔ Rises p r s v) (vw : Rises p r s v ↔ Rises p r s w)
    (copy : T.IsRectangle p r s v w c d) (beyond : T.time p r u⁻¹ ≤ T.time p r c⁻¹) : w = v * u⁻¹ * v := by
  have := h.later
  have := h.nearer
  have := h'.later
  have := h'.nearer
  -- The strand through `u` lies between the two, so it takes that route as well.
  obtain ⟨z, first⟩ : ∃ z, T.IsRectangle p r s v w u z :=
    ⟨_, by simpa only [inv_inv] using (copy.inv.cut hr (inv_mem_meets.2 h.left) h.nearer.le beyond).inv⟩
  have width := first.time_inv_add_time_inv hr vw
  have length := (first.time_add_time hs).1 uv.symm
  -- On the way it passes `v`. So after `v` the arc repeats its route from `u` to `v`, and that brings it to `w`.
  have late := h.first z first.hd (by omega) (by omega)
  have second := first.symm.cut hs h.right h.later.le late
  have width' := second.time_inv_add_time_inv hr uv
  have length' := (second.time_add_time hs).1 uv
  have late' := h'.first _ second.hd (by omega) (by omega)
  exact eq_of_time_eq hs h'.right second.hd (by omega)

/-! ## Consecutive returns -/

/-- An earlier strand passes both returns on the side away from the start of `s`. So they have the same direction. -/
theorem Repeats.rises_iff (h : T.Repeats p r s u v) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s))
    (hu : u ∈ T.returns p r s) (hv : v ∈ T.returns p r s) : Rises p r s u ↔ Rises p r s v :=
  let ⟨_, _, h, early, early'⟩ := h
  h.rises_iff hr (time_inv_lt hr hs h.hc hu (lt_of_not_ge (mt (time_le_time hs h.ha h.hc).1 early)))
    (time_inv_lt hr hs h.hd hv (lt_of_not_ge (mt (time_le_time hs h.hb h.hd).1 early')))

namespace Consecutive

theorem inv (h : T.Consecutive p r s u v) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s)) :
    T.Consecutive p s r v⁻¹ u⁻¹ := by
  refine ⟨inv_mem_returns h.right, inv_mem_returns h.left, inv_injective.ne h.ne.symm,
    h.before.inv hr hs h.left.1 h.right, fun w hw after before => ?_⟩
  have hw' := inv_mem_returns hw
  rw [← inv_inv w] at after before
  simpa only [inv_eq_iff_eq_inv, or_comm] using
    h.between _ hw' (before.of_inv hr hs h.left hw'.1) (after.of_inv hr hs hw' h.right.1)

theorem not_before (h : T.Consecutive p r s u v) : ¬ Before p s v u := fun k =>
  h.ne (h.before.antisymm k h.left.1 h.right.1.1)

/-- The next return is the first crossing that is nearer to the start of `s`. -/
theorem time_le (h : T.Consecutive p r s u v) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s)) (hz : z ∈ T.meets p r s)
    (nearer : T.time p r z⁻¹ < T.time p r u⁻¹) : T.time p s v ≤ T.time p s z := by
  obtain ⟨w, ⟨hw, lt⟩, least⟩ := Set.exists_min_image {w | w ∈ T.meets p r s ∧ T.time p r w⁻¹ < T.time p r u⁻¹}
    (T.time p s) ((finite_meets T p r s).sep _) ⟨z, hz, nearer⟩
  have return_w : w ∈ T.returns p r s := (mem_returns_iff hr hs).2 ⟨hw, fun y hy before => by
    rw [← time_inv_le_time_inv hr hw hy]
    refine le_of_not_gt fun gt => gt.ne ?_
    rw [eq_of_time_eq hs hy hw (((time_le_time hs hy hw).2 before).antisymm (least y ⟨hy, gt.trans lt⟩))]⟩
  refine le_trans (le_of_not_gt fun gt => ?_) (least z ⟨hz, nearer⟩)
  obtain rfl | rfl := h.between w return_w (((time_inv_le_time_inv hr hw h.left.1).1 lt.le).of_inv hr hs h.left hw)
    ((time_le_time hs hw h.right.1).1 gt.le) <;> omega

/-- A chord that leaves `r` between two consecutive returns has the first of them as its last shared return. -/
theorem isLastShared {y : Cusp} (h : T.Consecutive p r s u v) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s))
    (hu : u ∈ T.meets p y s) (hv : v ∉ T.meets p y s) : T.IsLastShared p r s y u :=
  ⟨h.left.1, hu, fun _ hw shared => (time_inv_le_time_inv hr h.left.1 hw).1 <| le_of_not_gt fun lt =>
    hv (((time_le_time hs h.right.1 hw).1 (h.time_le hr hs hw lt)).mem_meets h.right.1.1 shared)⟩

theorem isNextNearer (h : T.Consecutive p r s u v) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s)) :
    T.IsNextNearer p r s u v :=
  have later := lt_of_not_ge (mt (time_le_time hs h.right.1 h.left.1).1 h.not_before)
  ⟨h.left.1, h.right.1, later, time_inv_lt hr hs h.left.1 h.right later, fun _ hz _ => h.time_le hr hs hz⟩

/-- **A spiral of returns goes on as long as both arcs repeat themselves.** -/
theorem step_eq (h : T.Consecutive p r s u v) (h' : T.Consecutive p r s v w) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s))
    (back : T.Repeats p s r v⁻¹ u⁻¹) (on : T.Repeats p r s v w) : w * v⁻¹ = v * u⁻¹ := by
  have uv : Rises p r s v ↔ Rises p r s u := by
    rw [← not_iff_not, ← rises_inv_iff h.left.1, ← rises_inv_iff h.right.1]
    exact back.rises_iff hs hr (inv_mem_returns h.right) (inv_mem_returns h.left)
  have vw := on.rises_iff hr hs h'.left h'.right
  obtain ⟨c, d, copy, early, -⟩ := on
  exact mul_inv_eq_iff_eq_mul.2 <| (h.isNextNearer hr hs).step_eq (h'.isNextNearer hr hs) hr hs uv.symm vw copy <|
    le_of_not_gt fun lt => early ((time_le_time hs copy.ha copy.hc).1 (h.time_le hr hs copy.hc lt))

end Consecutive

end Triangulation

end MappingClasses
