import MappingClasses.Returns.FirstCrossing
import MappingClasses.Curves.Axes

/-!
# Closest returns form a chain

A crossing gives a simple arc exactly when no other crossing comes before it both on `r` and on `s` (`mem_returns_iff`).
This is plain in a drawing, where the arc follows `r` and then `s`, and the private lemmas check it from the cyclic
order. So the returns come along `r` in the reverse of their order along `s`.

Two arcs from `p` make the same crossings with `s` until they part. Of the returns that they share, the last is the
nearest to the start of `s`, so it is the one that best survives a change of `s`.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

variable {T : Triangulation} {a b p r r' s s' : Cusp} {u v x : Perm Cusp}

/-- If the steps of a deck transformation from `a` and from `b` overlap, then both go the same way round the circle. -/
private theorem same_side (hx : x ∈ T.deck) (overlap : x a = b ∨ Linked a (x a) b (x b)) (ha : a ∈ leftOf x) :
    b ∈ leftOf x := by
  obtain rfl | l := overlap
  · simpa [leftOf] using preservesOrder_of_mem hx ha
  by_cases fixed : ∃ q, x q = q
  · obtain ⟨q, fixed⟩ := fixed
    have side {c : Cusp} (ne : c ≠ x c) (k : ℤ) (e : x = T.loop q ^ k) : c ∈ leftOf x ↔ k < 0 := by
      have order := @ccw_zpow_loop_iff T q c
      have ne' : c ≠ q := fun h => ne (by rw [h, fixed])
      have k₀ : k ≠ 0 := fun h => ne (by simp [e, h])
      have h₁ : Ccw q (x c) c ↔ k < 0 := by simpa [e] using @order k 0 ne'
      have h₂ : Ccw q c (x⁻¹ c) ↔ k < 0 := by simpa [e] using @order 0 (-k) ne'
      have h₃ : Ccw q c (x c) ↔ 0 < k := by simpa [e] using @order 0 k ne'
      have h₄ : Ccw q (x⁻¹ c) c ↔ 0 < k := by simpa [e] using @order (-k) 0 ne'
      show Ccw (x c) c (x⁻¹ c) ↔ _
      obtain lt | lt := lt_or_gt_of_ne k₀
      · exact iff_of_true (by by_picture [h₁.2 lt, h₂.2 lt]) lt
      · exact iff_of_false (by by_picture [h₃.2 lt, h₄.2 lt]) lt.not_gt
    obtain ⟨k, e⟩ := exists_eq_zpow_loop hx fixed
    exact (side l.ne_right k e).2 ((side l.ne_left k e).1 ha)
  · have h := isHyperbolic hx (not_exists.1 fixed)
    exact by_contra fun hb => h.not_linked ha (h.apply_mem_leftOf.2 ha) hb (mt h.apply_mem_leftOf.1 hb) l

/-- No deck transformation turns over the strip between a lift of a simple arc and its image. -/
private theorem not_half_turn (h : T.IsArc (a, b)) (hx : x ∈ T.deck) (hp : Ccw p a b) (hxp : Ccw (x b) (x a) p)
    (near : Shields p (x a) (x b) a b) (far : x p = a ∨ Ccw a (x p) b) : False := by
  have order := preservesOrder_of_mem hx
  have simple : ¬ Linked (x a) (x b) (x⁻¹ a) (x⁻¹ b) :=
    (h.apart.congr (sameArc_smul hx _) (sameArc_smul (inv_mem hx) _)).not_linked
  have hxa : x a = b ∨ Ccw b (x a) p := by by_picture [hp, hxp, near]
  have hxb : x b = a ∨ Ccw p (x b) a := by by_picture [hp, hxp, near]
  have ha : ¬ Ccw p (x⁻¹ a) b := by
    rw [← order.ccw_iff, Perm.coe_inv, apply_symm_apply]
    by_picture [hp, hxb, far]
  have hb : x⁻¹ b = a ∨ Ccw p (x⁻¹ b) a := by
    rw [← order.ccw_iff, Perm.coe_inv, apply_symm_apply, symm_apply_eq]
    by_picture [hp, hxa, far]
  have twice {c : Cusp} (ne : x c ≠ c) : x c ≠ x⁻¹ c := fun e =>
    ne (apply_eq_of_pow_apply_eq hx (n := 2) (by omega) (by rw [pow_two, Perm.mul_apply, e]; simp))
  have ne : x a ≠ x⁻¹ a := twice (by by_picture [hp, hxa])
  have ne' : x b ≠ x⁻¹ b := twice (by by_picture [hp, hxb])
  have same : Ccw (x a) a (x⁻¹ a) ↔ Ccw (x b) b (x⁻¹ b) := by
    have step (c : Cusp) : Ccw (x (x c)) (x c) (x⁻¹ (x c)) ↔ Ccw (x c) c (x⁻¹ c) := by
      simpa using order.ccw_iff (x := x c) (y := c) (z := x⁻¹ c)
    obtain e | e | l : x a = b ∨ x b = a ∨ Linked a (x a) b (x b) := by by_picture [hp, hxa, hxb]
    · rw [← step a, e]
    · rw [← step b, e]
    · exact ⟨same_side hx (.inr l), same_side hx (.inr l.symm)⟩
  by_picture [hp, hxa, ha, ne, hxb, hb, ne', same, simple]

/-- A crossing that comes before a simple crossing on both arcs is that crossing. -/
private theorem Rises.eq_of_before (up : Rises p r s v) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s))
    (hv : v ∈ T.returns p r s) (hu : u ∈ T.meets p r s) (h : Before p s u v) (h' : Before p r u⁻¹ v⁻¹) : u = v := by
  by_cases up' : Rises p r s u
  · refine eq_of_mem_meets hr hu hv.1 (by_contra fun ne => ?_)
    have := up'.ccw_inv up hu.1 hv.1.1 hs hv.2 (by by_picture [up', up.1, h.1, ne])
    by_picture [(rises_iff hu.1).1 up', this, h'.1]
  -- For opposite directions, `r` and a second lift of `r` run opposite ways between the two lifts of `s`.
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ T.deck, u = x * v := ⟨u * v⁻¹, mul_mem hu.1 (inv_mem hv.1.1), by simp⟩
  have down : Ccw p (x (v s)) r ∧ Ccw p r (x (v p)) := by
    have cross := hu.2
    simp only [Rises, Perm.mul_apply] at cross up'
    by_picture [cross, up']
  have near : Shields p (x (v p)) (x (v s)) (v p) (v s) := h
  have behind : Shields (x (v p)) p r (x p) (x r) := by simpa using (preservesOrder_of_mem hu.1).shields_iff.2 h'
  have simple : ¬ Linked p (v p) (x p) (x (v p)) := hv.2.apart x hx
  refine (not_half_turn (a := v p) (b := v s) (hs.congr (sameArc_smul hv.1.1 _)) hx (up.1.trans up.2)
    (down.1.trans down.2).rotate near ?_).elim
  have inside : x p = r ∨ Ccw p (x p) r := by by_picture [down, preservesOrder_of_mem hx (up.1.trans up.2), behind.1]
  by_picture [up, down.2, inside, simple]

/-- If the arc of a crossing crossed itself, then its part along `r` would cross its part along `s`. -/
private theorem Rises.isArc (up : Rises p r s v) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s)) (hv : v ∈ T.deck)
    (closest : ∀ u ∈ T.meets p r s, Before p s u v → Before p r v⁻¹ u⁻¹) : T.IsArc (p, v p) := by
  have record {x} (hx : x ∈ T.deck) (h : Shields p (x (v p)) (x (v s)) (v p) (v s)) :
      Shields (x (v p)) (x p) (x r) p r := by
    have mem := mul_mem hx hv
    simpa using (preservesOrder_of_mem mem).shields_iff.2 (closest (x * v) ⟨mem, h.linked (up.mem hv).2⟩ h)
  have key {x} (hx : x ∈ T.deck) (h₁ : Ccw p (x (v p)) (v p)) (h₂ : Ccw p (v p) (x p)) : False := by
    have order := preservesOrder_of_mem hx
    have simple_r : ¬ Linked p r (x p) (x r) := hr.apart x hx
    have simple_s : ¬ Linked (v p) (v s) (x (v p)) (x (v s)) := (hs.congr (sameArc_smul hv _)).apart x hx
    by_cases side : Ccw p r (x p)
    · have late : x r = r ∨ Ccw r (x r) (x p) := by by_picture [up.1, h₁, side, order up.1, simple_r]
      have : Ccw p r (x (v s)) := by by_picture [side, late, order up.2]
      have := record hx (by by_picture [up, h₁, this, simple_s])
      by_picture [h₁.trans up.1, side, late, this]
    · have early : x (v s) = v p ∨ Ccw (x (v p)) (x (v s)) (v p) := by
        by_picture [up, h₁, h₂, side, order (up.1.trans up.2), simple_s]
      have inside : Ccw (x (v p)) (x r) (v p) := by by_picture [h₁, h₂, early, order up.1, order up.2]
      have near : Shields (x p) (v p) (v s) (x (v p)) (x (v s)) := by by_picture [up, h₁, h₂, side, early]
      have := order.shields_iff.2 (record (inv_mem hx) (order.shields_iff.1 (by simpa using near)))
      simp only [Perm.coe_inv, apply_symm_apply] at this
      by_picture [up.1, h₁, inside, this.2]
  refine ⟨up.1.ne₁₂, fun x hx (l : Linked p (v p) (x p) (x (v p))) => ?_⟩
  obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := l
  · refine key (inv_mem hx) ?_ ?_ <;> rw [← (preservesOrder_of_mem hx).ccw_iff, Perm.coe_inv, apply_symm_apply] <;>
      by_picture [h₁, h₂]
  · exact key hx h₁ h₂.rotate.rotate

/-- The later of two returns along `r` is the earlier one along `s`. -/
theorem Before.inv (h : Before p s u v) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s)) (hu : u ∈ T.meets p r s)
    (hv : v ∈ T.returns p r s) : Before p r v⁻¹ u⁻¹ := by
  refine (before_total hr (inv_mem_meets.2 hv.1) (inv_mem_meets.2 hu)).elim id fun h' => ?_
  obtain rfl : u = v := by
    obtain up | up := rises_or_rises hv.1
    · exact up.eq_of_before hr hs hv hu h h'
    · exact inv_injective (up.eq_of_before hs hr (inv_mem_returns hv) (inv_mem_meets.2 hu) h' (by simpa using h))
  exact .refl

/-- **A crossing has a simple arc exactly if it is nearer to the start of `s` than all earlier crossings.** -/
theorem mem_returns_iff (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s)) :
    v ∈ T.returns p r s ↔ v ∈ T.meets p r s ∧ ∀ u ∈ T.meets p r s, Before p s u v → Before p r v⁻¹ u⁻¹ := by
  refine ⟨fun hv => ⟨hv.1, fun u hu h => h.inv hr hs hu hv⟩, fun ⟨hv, closest⟩ => ⟨hv, ?_⟩⟩
  obtain up | up := rises_or_rises hv
  · exact up.isArc hr hs hv.1 closest
  refine inv_inv v ▸ (up.isArc hs hr (inv_mem hv.1) fun u hu h => ?_).inv (inv_mem hv.1)
  have hu' := inv_mem_meets.2 hu
  rw [inv_inv]
  refine (before_total hs hv hu').elim id fun k => ?_
  rw [h.antisymm (by simpa using closest _ hu' k) hu (inv_mem hv.1), inv_inv]
  exact .refl

/-- A crossing that is nearer to the start of `s` than a return comes after that return. -/
theorem Before.of_inv (h : Before p r v⁻¹ u⁻¹) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s)) (hu : u ∈ T.returns p r s)
    (hv : v ∈ T.meets p r s) : Before p s u v := by
  simpa using h.inv hs hr (inv_mem_meets.2 hv) (inv_mem_returns hu)

/-! ## The last return that two arcs share -/

/-- Of the crossings with `s` that `r` has in common with the chord from `p` to `y`, the crossing `u` is the nearest to
the start of `s`. -/
structure Triangulation.IsLastShared (T : Triangulation) (p r s y : Cusp) (u : Perm Cusp) : Prop where
  mem : u ∈ T.meets p r s
  shared : u ∈ T.meets p y s
  nearest : ∀ v ∈ T.meets p r s, v ∈ T.meets p y s → Before p r u⁻¹ v⁻¹

theorem Triangulation.IsLastShared.conj {T' : Triangulation} {φ : Perm Cusp} (h : T.IsLastShared p r s r' u)
    (hφ : IsLift T T' φ) : T'.IsLastShared (φ p) (φ r) (φ s) (φ r') (φ * u * φ⁻¹) := by
  refine ⟨hφ.conj_mem_meets.2 h.mem, hφ.conj_mem_meets.2 h.shared, fun v hv hv' => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ w, v = φ * w * φ⁻¹ := ⟨φ⁻¹ * v * φ, by simp [mul_assoc]⟩
  simpa [mul_assoc] using hφ.before_conj.2 (h.nearest v (hφ.conj_mem_meets.1 hv) (hφ.conj_mem_meets.1 hv'))

theorem Triangulation.IsLastShared.mem_returns (h : T.IsLastShared p r s r' u) (hr : T.IsArc (p, r))
    (hs : T.IsArc (p, s)) : u ∈ T.returns p r s :=
  (mem_returns_iff hr hs).2 ⟨h.mem, fun v hv k => h.nearest v hv (k.mem_meets hv.1 h.shared)⟩

/-- If four arcs have a common return, then the last shared return is one. -/
theorem Triangulation.IsLastShared.isCommonReturn (h : T.IsLastShared p r s r' u) (hr : T.IsArc (p, r))
    (hr' : T.IsArc (p, r')) (hs : T.IsArc (p, s)) (common : T.IsCommonReturn p r r' s s' v) :
    T.IsCommonReturn p r r' s s' u := by
  obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := common
  have simple := (h.mem_returns hr hs).2
  have nearer := h.nearest v h₀₀.1 h₁₀.1
  have nearer' := (nearer.of_inv hr hs h₀₀ h.mem).inv hr' hs h₁₀.1 ⟨h.shared, simple⟩
  exact ⟨⟨h.mem, simple⟩, ⟨inv_mem_meets.1 (nearer.mem_meets (inv_mem h.mem.1) (inv_mem_meets.2 h₀₁.1)), simple⟩,
    ⟨h.shared, simple⟩, inv_mem_meets.1 (nearer'.mem_meets (inv_mem h.mem.1) (inv_mem_meets.2 h₁₁.1)), simple⟩

end MappingClasses
