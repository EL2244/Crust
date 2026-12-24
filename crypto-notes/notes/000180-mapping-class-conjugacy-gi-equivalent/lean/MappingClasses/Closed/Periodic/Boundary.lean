import MappingClasses.Closed.Periodic.Border
import MappingClasses.Closed.Pushing.Curves
import MappingClasses.Circle.Rotation

/-!
# A boundary line covers a simple curve

Let the loop `θ` translate along a boundary line, in the sense of `Border`. We show that it is a power of a simple loop
(`Sweeps.exists_wall`). The line crosses neither its own translates nor the walls of the given curves. So `θ` fixes a
wall of one such curve, or preserves a region between its walls. In the second case it is a closed path that misses the
curve, and the puncture on it. Then its axis in the cover of the punctured surface crosses none of its translates, and
covers a simple curve. The same cases show that the fundamental group has no torsion.

The first lemmas take place in the cover of the punctured surface. There a region `V` between the axes of a curve system
is the set of axes that have it on their right, and `walls V` consists of those that bound it.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Lines

variable {T : Triangulation} {R V : Set (Perm Cusp)} {β γ δ η : Perm Cusp} {a : Chord}

private theorem conj_mem_walls (hδ : δ ∈ T.deck) (keeps : conjSet δ V = V) (h : γ ∈ walls V) :
    δ * γ * δ⁻¹ ∈ walls V := by
  rw [← keeps, ← conjSet_walls (IsLift.of_mem hδ).preservesOrder]
  exact conj_mem_conjSet.2 h

/-- If `δ` preserves a region and keeps a point behind one wall, it translates along that wall. -/
private theorem exists_eq_zpow (hR : T.IsCurveSystem R) (hV : IsRegion R V) (hδ : δ ∈ T.deck) (keeps : conjSet δ V = V)
    (h : γ ∈ walls V) {x : Cusp} (hx : x ∈ leftOf γ) (hx' : δ x ∈ leftOf γ) : ∃ k : ℤ, δ = γ ^ k :=
  (hR.isCurve γ (hV.subset h.1)).exists_zpow_of_conj_eq hδ (hR.eq_of_mem_walls hV (conj_mem_walls hδ keeps h) h
    ((apply_mem_leftOf_conj (IsLift.of_mem hδ).preservesOrder).2 hx) hx')

/-- Seen from a region, each wall lies on one side of any axis in the region. -/
private theorem leftOf_subset_or (hR : T.IsCurveSystem R) (hV : IsRegion R V) (hδ : δ ∈ T.deck) (hyp : IsHyperbolic δ)
    (keeps : conjSet δ V = V) (h : β ∈ V) : leftOf β ⊆ leftOf δ ∨ leftOf β ⊆ leftOf δ⁻¹ := by
  obtain ⟨γ, wall, sub⟩ := hR.exists_wall hV h
  have hγ := hR.isHyperbolic (hV.subset wall.1)
  have along {x : Cusp} (hx : x ∈ leftOf γ) (hx' : δ x ∈ leftOf γ) : leftOf γ ⊆ leftOf δ ∨ leftOf γ ⊆ leftOf δ⁻¹ := by
    obtain ⟨(_ | n) | n, rfl⟩ := exists_eq_zpow hR hV hδ keeps wall hx hx'
    · exact (hyp.apply_ne x (by simp)).elim
    · exact .inl (by rw [Int.ofNat_eq_natCast, zpow_natCast, hγ.leftOf_pow n.succ_pos])
    · exact .inr (by rw [zpow_negSucc, inv_inv, hγ.leftOf_pow n.succ_pos])
  refine Or.imp sub.trans sub.trans ?_
  rcases (hγ.not_crosses_iff hyp).1 ((hR.exists_conjSet_eq_iff hδ).1 ⟨V, hV, keeps⟩ γ
    (hV.subset wall.1)) with h | h | h | h
  · exact .inl h
  · exact hyp.exists_left.elim fun x hx => along (h hx) (h (hyp.apply_mem_leftOf.2 hx))
  · exact .inr h
  · exact hyp.inv.exists_left.elim fun x hx => along (h hx) (h (by simpa using hyp.inv.inv_apply_mem_leftOf.2 hx))

/-- Axes in different regions do not cross. -/
private theorem conjSet_eq_of_crosses (hR : T.IsCurveSystem R) (hV : IsRegion R V) (hδ : δ ∈ T.deck) (hη : η ∈ T.deck)
    (keeps : conjSet δ V = V) (crosses : Crosses δ (η * δ * η⁻¹)) : conjSet η V = V := by
  have hW : IsRegion R (conjSet η V) := preserves_iff.1 (hR.preserves hη) ▸ hV.conj (IsLift.of_mem hη).preservesOrder
  have hδ' := mul_mem (mul_mem hη hδ) (inv_mem hη)
  have hyp := T.isHyperbolic hδ (crosses.apply_ne hδ)
  have hyp' := T.isHyperbolic hδ' (crosses.symm.apply_ne hδ')
  refine (hV.eq_of_subset hW fun γ hγ => ?_).symm
  by_contra outside
  have h₁ := leftOf_subset_or hR hV hδ hyp keeps hγ
  have h₂ := leftOf_subset_or hR hW hδ' hyp' (by rw [← conjSet_mul, inv_mul_cancel_right, conjSet_mul, keeps])
    ((hW.inv_mem_iff γ (hV.subset hγ)).2 outside)
  rw [hyp.leftOf_inv] at h₁
  rw [hyp'.leftOf_inv, (hR.isHyperbolic (hV.subset hγ)).leftOf_inv] at h₂
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, d, hd⟩ := (hyp.crosses_iff hyp').1 crosses
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  exacts [hd.2 (h₂ fun h => hd.1 (h₁ h)), h₂ (fun h => hc.1 (h₁ h)) hc.2, hb.2 (h₂ fun h => h₁ h hb.1),
    h₂ (fun h => h₁ h ha.1) ha.2]

/-- An axis that crosses none of its translates covers a curve. -/
private theorem exists_isCurve_pow_eq (hδ : δ ∈ T.deck) (hyp : IsHyperbolic δ)
    (simple : ∀ η ∈ T.deck, ¬ Crosses δ (η * δ * η⁻¹)) : ∃ τ, T.IsCurve τ ∧ ∃ n : ℕ, τ ^ n = δ := by
  obtain ⟨τ, hτ, n, pos, root, generates⟩ := T.exists_root hδ hyp
  have ne (z : Cusp) : τ z ≠ z := fun h => hyp.apply_ne z (root ▸ Perm.pow_apply_eq_self_of_apply_eq_self h n)
  have hτ' := T.isHyperbolic hτ ne
  have left : leftOf τ = leftOf δ := by rw [← root, hτ'.leftOf_pow pos]
  refine ⟨τ, ⟨hτ, ne, fun σ hσ m eq => ?_, fun η hη crosses => simple η hη ?_⟩, n, root⟩
  · have hσ' := T.isHyperbolic hσ fun z h => ne z (eq ▸ Perm.pow_apply_eq_self_of_apply_eq_self h m)
    have pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact ne ⊤ (by simp [← eq]))
    obtain ⟨k, rfl⟩ := generates σ hσ fun z => by rw [← left, ← eq, hσ'.leftOf_pow pos, hσ'.apply_mem_leftOf]
    have : k * m = 1 := hτ'.zpow_injective (by simpa [zpow_mul] using eq)
    exact_mod_cast Int.eq_one_of_mul_eq_one_left (by omega) this
  · simpa only [Crosses, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, conj_inv,
      leftOf_conj (IsLift.of_mem hη).preservesOrder, hyp.leftOf_inv, hτ'.leftOf_inv, left] using crosses

variable [T.IsClosed] {θ : Perm T.Circle} {Λ U : Set T.Circle}

/-- The region that lies beyond the curve on the right of an arc. -/
private abbrev room (T : Triangulation) (a : Chord) : Set (Perm Cusp) := regionRight (T.pushOffs a) (T.beside a)

private theorem beside_mem : T.beside a ∈ T.pushOffs a := subset_saturate (.inl rfl)

/-- Every cusp lies behind a wall of that region. -/
private theorem exists_wall_room (ha : T.IsArc a) (z : Cusp) : ∃ β ∈ walls (room T a), z ∈ leftOf β := by
  have hR := ha.isCurveSystem_pushOffs
  by_contra! none
  have eq := (hR.eq_regionAt_iff (hR.isRegion_regionRight beside_mem)).2 none
  have keeps : conjSet (T.loop z) (room T a) = room T a := by
    rw [room, eq, conjSet_regionAt (IsLift.of_mem (T.loop_mem z)).preservesOrder,
      preserves_iff.1 (hR.preserves (T.loop_mem z)), T.loop_apply_self]
  have ne : T.loop z * T.beside a * (T.loop z)⁻¹ ≠ T.beside a := fun eq => by
    obtain ⟨k, eq⟩ := ha.isCurve_beside.exists_zpow_of_conj_eq (T.loop_mem z) eq
    have ne : k ≠ 0 := fun zero => T.loop_ne_one z (by simpa [zero] using eq)
    exact (ha.isCurve_beside.isHyperbolic.zpow ne).apply_ne z (eq ▸ T.loop_apply_self z)
  have := (ha.adjacent_iff.2 ⟨_, conj_mem_walls (T.loop_mem z) keeps (hR.mem_walls_regionRight beside_mem), ne,
    rfl⟩).2.1.1
  simp [ha.isCurve_beside.axis_deck_conj (T.loop_mem z), ha.axis_beside] at this

/-- Its walls run beside lifts of the arc, with the arc behind them. -/
private theorem inv_beside_notMem (ha : T.IsArc a) {b : Chord} (hb : b ∈ T.arcs {a}) (arc : T.IsArc b) :
    (T.beside b)⁻¹ ∉ walls (room T a) := fun wall => by
  have hR := ha.isCurveSystem_pushOffs
  have hV := hR.isRegion_regionRight (beside_mem (a := a))
  have mem := arc.isCurve_beside.mem
  obtain ⟨β, hβ, left⟩ := exists_wall_room ha b.1
  have keeps : conjSet (T.beside b) (room T a) = room T a := by
    rw [room, ((hR.mem_walls_iff hV).1 wall).2, conjSet_regionRight (IsLift.of_mem mem).preservesOrder,
      preserves_iff.1 (hR.preserves mem), mul_inv_cancel, one_mul]
  obtain ⟨k, eq⟩ := exists_eq_zpow hR hV mem keeps hβ left
    (arc.beside_apply ▸ ((ha.avoids_of_mem_pushOffs (hV.subset hβ.1)).iff hb).1 left)
  obtain ⟨rfl, -⟩ | ⟨eq, -⟩ := arc.isCurve_beside.eq_of_zpow_eq (hR.isCurve β (hV.subset hβ.1)) one_ne_zero
    ((zpow_one _).trans eq)
  · exact (hV.inv_mem_iff _ (hV.subset hβ.1)).1 wall.1 hβ.1
  · exact (hR.isHyperbolic (hV.subset hβ.1)).mem_leftOf_inv.1 (eq ▸ arc.runsBeside.mem_leftOf) left

/-- A loop that takes the wall to an adjacent one can be drawn in the region. -/
private theorem exists_push_eq (ha : T.IsArc a) (hθ : θ ∈ T.pi)
    (adjacent : (T.wall a).rev.Adjacent (θ (T.wall a)).rev) :
    ∃ δ ∈ T.deck, T.push δ = θ ∧ conjSet δ (room T a) = room T a := by
  have hR := ha.isCurveSystem_pushOffs
  have hV := hR.isRegion_regionRight (beside_mem (a := a))
  obtain ⟨β, wall, -, axis⟩ := ha.adjacent_iff.1 adjacent
  obtain ⟨δ, hδ, rfl⟩ : T.SameCurve (T.beside a) β := by
    obtain ⟨b, hb, eq⟩ := ha.mem_pushOffs.1 (hV.subset wall.1)
    have arc : T.IsArc b := ha.isArcSystem.lifted.isArcSystem.isArc hb
    obtain rfl := eq.resolve_right fun eq => inv_beside_notMem ha hb arc (eq ▸ wall)
    obtain ⟨a, rfl, same | same⟩ := hb
    · exact same.sameCurve_beside ha
    obtain ⟨δ, hδ, eq⟩ := same.sameCurve_beside ha.swap
    rw [← eq, ha.swap.isCurve_beside.axis_deck_conj hδ, ha.swap.axis_beside, ha.wall_swap] at axis
    exact (Circle.apply_ne_rev (mul_mem (inv_mem (push_mem_pi hδ)) hθ) (T.wall a) (by simp [← axis])).elim
  rw [ha.isCurve_beside.axis_deck_conj hδ, ha.axis_beside] at axis
  obtain ⟨k, eq⟩ := Circle.exists_eq_zpow_push (x := T.wall a) (mul_mem (inv_mem (push_mem_pi hδ)) hθ)
    (by simp [← axis])
  have hk := zpow_mem ha.isCurve_beside.mem k
  refine ⟨_, mul_mem hδ hk, ?_, ?_⟩
  · rw [push_mul hδ hk, push_zpow ha.isCurve_beside.mem, ← ha.isCurve_beside.push_axis, ha.axis_beside, ← eq,
      mul_inv_cancel_left]
  · rw [conjSet_regionRight (IsLift.of_mem (mul_mem hδ hk)).preservesOrder,
      preserves_iff.1 (hR.preserves (mul_mem hδ hk)), room, ((hR.mem_walls_iff hV).1 wall).2]
    congr 1
    group

/-- A loop fixes a wall of a given curve, or translates across one, or preserves a region. -/
private theorem fixes_or_nested_or_adjacent (hθ : θ ∈ T.pi) (x : T.Circle) :
    (∃ D, θ D = D) ∨ (∃ D ∈ x.walls, D.Nested (θ D)) ∨
      ∃ D ∈ x.walls, ∃ y, (y = x ∨ y = x.rev) ∧ (D = y ∨ D.Nested y) ∧ D.rev.Adjacent (θ D).rev := by
  by_contra! none
  have mod := pi_le_mod hθ
  have S : Surrounds x.walls θ := by
    refine ⟨⟨{x}, by simp⟩, mod, fun y => ⟨fun h => by simpa using Circle.apply_mem_walls (inv_mem hθ) h,
      Circle.apply_mem_walls hθ⟩, fun y hy => (small_or mod y).resolve_right ?_⟩
    simp only [not_or]
    exact ⟨Circle.not_transverse_of_mem_walls (Circle.apply_mem_walls hθ y.self_mem_walls), Circle.apply_ne_rev hθ y,
      none.1 y, none.2.1 y hy, none.2.1 _ (Circle.rev_mem_walls hy)⟩
  obtain ⟨y, eq, hy, small⟩ : ∃ y, (y = x ∨ y = x.rev) ∧ y ∈ x.walls ∧ Small θ y := by
    rcases S.small x x.self_mem_walls with h | h
    exacts [⟨x, .inl rfl, x.self_mem_walls, h⟩, ⟨_, .inr rfl, Circle.rev_mem_walls x.self_mem_walls, h⟩]
  obtain ⟨D, near, lies⟩ := small.exists_nearest mod S.few hy
  have same := Circle.walls_eq (Circle.rev_mem_walls near.mem)
  refine none.2.2 D near.mem y eq lies ⟨same ▸ Circle.rev_mem_walls (S.nearest_apply near).mem,
    by by_picture [back D, back (θ D), near.small], fun z hz h => ?_⟩
  exact (S.nearest_apply near).maximal z (same ▸ hz) (by by_picture [back (θ D), h.2])
    (S.small_of_misses near (same ▸ hz) h.1)

/-- The fundamental group of a closed surface has no torsion. -/
theorem eq_one_of_pow_eq_one (hθ : θ ∈ T.pi) {n : ℕ} (pos : 0 < n) (pow : θ ^ n = 1) : θ = 1 := by
  obtain ⟨D, h⟩ | ⟨D, -, h⟩ | ⟨D, -, -, -, -, h⟩ := fixes_or_nested_or_adjacent hθ default
  · exact (preservesOrder_of_mem_mod (pi_le_mod hθ)).eq_one_of_apply_eq pos pow h
  · exact (not_nested_apply (pi_le_mod hθ) pos pow D h).elim
  obtain ⟨δ, hδ, rfl, keeps⟩ := exists_push_eq D.isArc hθ (by simpa using h)
  have hR := D.isArc.isCurveSystem_pushOffs
  have curve := D.isArc.isCurve_beside
  have fixes : δ ^ n * T.beside D.chord * (δ ^ n)⁻¹ = T.beside D.chord := by
    by_contra ne
    have := (D.isArc.adjacent_iff.2 ⟨_, conj_mem_walls (pow_mem hδ n) (preserves_iff.1 ((preserves_iff.2 keeps).pow n))
      (hR.mem_walls_regionRight beside_mem), ne, rfl⟩).2.1.1
    simp [curve.axis_deck_conj (pow_mem hδ n), D.isArc.axis_beside, push_pow hδ, pow] at this
  obtain ⟨k, eq⟩ := curve.exists_zpow_of_conj_eq (pow_mem hδ n) fixes
  have one : D.push ^ k = 1 := by
    rw [← pow, ← push_pow hδ, eq, push_zpow curve.mem, ← curve.push_axis, D.isArc.axis_beside, wall_chord]
  have ne : T.push δ D ≠ D ∧ T.push δ D ≠ D.rev := by by_picture [back D, back (T.push δ D), h.2.1]
  obtain rfl := eq_zero_of_slide_eq (k := k) ne.1 ne.2 (by simp [slide, one])
  rw [T.eq_one_of_pow_eq_one hδ pos (by simpa using eq), push_one]

namespace Sweeps

variable (S : Sweeps Λ θ U)
include S

omit [T.IsClosed] in
open Pointwise MulAction in
theorem zpow_mem (k : ℤ) {z : T.Circle} : (θ ^ k) z ∈ U ↔ z ∈ U :=
  mem_stabilizer_set.1 ((stabilizer _ U).zpow_mem (x := θ) (mem_stabilizer_set.2 S.apply_mem) k) z

/-- `θ` does not translate across a wall. -/
theorem not_nested (few : FewCurves Λ) (hθ : θ ∈ T.pi) {x D : T.Circle} (hx : x ∈ Λ) (inside : x ∈ U)
    (hD : D ∈ x.walls) : ¬ D.Nested (θ D) := by
  -- The images of `D` would approach the interval from one side, and infinitely many would lie between `D` and `x`.
  have half {θ : Perm T.Circle} {D : T.Circle} (hθ : θ ∈ T.pi) (hD : D ∈ x.walls) (keeps : ∀ n : ℕ, (θ ^ n)⁻¹ x ∈ U)
      (outside : D ∉ U) (left : Ccw D x D.rev) : ¬ D.Nested (θ D) := fun h => by
    have outside' := mt (S.rev_mem D (few.walls_subset hx hD)).1 outside
    have all {z : T.Circle} (hz : z ∈ U) : Ccw D z D.rev := by
      by_picture [left, ne_of_mem_of_not_mem hz outside, ne_of_mem_of_not_mem hz outside',
        S.interval x inside z hz D outside _ outside']
    have both (n : ℕ) : Ccw ((θ ^ n) D) x ((θ ^ n) D).rev ∧ Ccw ((θ ^ n) D) x.rev ((θ ^ n) D).rev := by
      have mem := pow_mem hθ n
      have := (S.rev_mem _ (few.walls_subset hx (Circle.apply_mem_walls (inv_mem mem) x.self_mem_walls))).2 (keeps n)
      rw [Circle.rev_apply (pi_le_mod (inv_mem mem))] at this
      simpa [Circle.rev_apply (pi_le_mod mem)] using
        And.intro ((ccw_map (pi_le_mod mem)).2 (all (keeps n))) ((ccw_map (pi_le_mod mem)).2 (all this))
    have mem : x ∈ D.walls := Circle.walls_eq hD ▸ x.self_mem_walls
    have between := (Circle.finite_nested mem).union (Circle.finite_nested (Circle.rev_mem_walls mem))
    obtain ⟨m, n, lt, eq⟩ := between.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => (θ ^ (n + 1)) D) fun n => by
      have first : D.Nested ((θ ^ (n + 1)) D) := by simpa using nested_pow_apply (pi_le_mod hθ) h n.succ_pos
      have wall := Circle.apply_mem_walls (pow_mem hθ (n + 1)) D.self_mem_walls
      have : ((θ ^ (n + 1)) D).Nested x ∨ ((θ ^ (n + 1)) D).Nested x.rev := by by_picture [back x, both (n + 1)]
      exact this.imp (⟨wall, first, ·⟩) (⟨wall, first, ·⟩)
    by_picture [eq, nested_pow_apply (pi_le_mod hθ) h (Nat.add_lt_add_right lt 1)]
  intro h
  have mod := pi_le_mod hθ
  have ends := S.rev_mem D (few.walls_subset hx hD)
  have outside : D ∉ U := fun mem => by
    have := S.forward _ (ends.2 mem)
    simp only [← Circle.rev_apply mod] at this
    by_picture [h, (Circle.nested_apply_iff mod).2 h, this]
  obtain left | right : Ccw D x D.rev ∨ Ccw D.rev x D.rev.rev := by
    by_picture [back D, ne_of_mem_of_not_mem inside outside, ne_of_mem_of_not_mem inside (mt ends.1 outside)]
  · exact half hθ hD (fun n => by simpa using (S.zpow_mem (-n)).2 inside) outside left h
  · refine half (inv_mem hθ) (Circle.rev_mem_walls hD) (fun n => by simpa using (S.zpow_mem n).2 inside)
      (mt ends.1 outside) right ?_
    rw [← Circle.rev_apply (inv_mem mod), nested_rev, ← Circle.nested_apply_iff mod]
    simpa using h

/-- If the line lies in a region, then it is the axis of a curve there. -/
private theorem exists_isCurve (keeps : ∀ p ∈ T.pi, ∀ w ∈ Λ, p w ∈ Λ) (ha : T.IsArc a) (inside : T.wall a ∈ U)
    (hδ : δ ∈ T.deck) (eq : T.push δ = θ) (fixes : conjSet δ (room T a) = room T a) :
    ∃ τ, T.IsCurve τ ∧ ∃ n : ℕ, τ ^ n = δ := by
  have hR := ha.isCurveSystem_pushOffs
  have hV := hR.isRegion_regionRight (beside_mem (a := a))
  -- Send each cusp to the wall of the region that hides it. This map between the two circles is monotone.
  choose β wall behind using exists_wall_room ha
  have natural {η : Perm Cusp} (hη : η ∈ T.deck) (fixes : conjSet η (room T a) = room T a) (z : Cusp) :
      T.axis (β (η z)) = T.push η (T.axis (β z)) := by
    rw [← (hR.isCurve _ (hV.subset (wall z).1)).axis_deck_conj hη, hR.eq_of_mem_walls hV (wall (η z))
      (conj_mem_walls hη fixes (wall z)) (behind _) ((apply_mem_leftOf_conj (IsLift.of_mem hη).preservesOrder).2
        (behind z))]
  have order {x y z : Cusp} (h : Ccw x y z) (h₁ : T.axis (β x) ≠ T.axis (β y)) (h₂ : T.axis (β y) ≠ T.axis (β z))
      (h₃ : T.axis (β z) ≠ T.axis (β x)) : Ccw (T.axis (β x)) (T.axis (β y)) (T.axis (β z)) :=
    ha.ccw_axis (wall x) (wall y) (wall z) (ne_of_apply_ne _ h₁) (ne_of_apply_ne _ h₂) (ne_of_apply_ne _ h₃) (behind x)
      (behind y) (behind z) h
  have step (z : Cusp) : T.axis (β (δ z)) = θ (T.axis (β z)) := eq ▸ natural hδ fixes z
  have start : T.axis (β a.1) ∈ U := by
    rwa [hR.eq_of_mem_walls hV (wall _) (hR.mem_walls_regionRight beside_mem) (behind _) ha.runsBeside.mem_leftOf,
      ha.axis_beside]
  have hyp : IsHyperbolic δ := T.isHyperbolic hδ fun z fixed => by
    simpa [← eq, push_of_mem_contractible (mem_contractible_of_apply_eq hδ fixed)] using S.forward _ inside
  -- The preimage of `U` is the right side of the axis of `δ`.
  have right {z : Cusp} (h : T.axis (β z) ∈ U) : z ∉ leftOf δ := fun left => by
    have forward := S.forward _ h
    simp only [← step] at forward
    by_picture [forward, order (show Ccw (δ (δ z)) (δ z) z by simpa [leftOf] using hyp.apply_mem_leftOf.2 left)]
  have side (z : Cusp) : T.axis (β z) ∈ U ↔ z ∉ leftOf δ := by
    refine ⟨right, fun hz => ?_⟩
    obtain ⟨c, hc⟩ := hyp.exists_left
    obtain ⟨k, between, -⟩ := hyp.existsUnique_floor hc (right start) hz
    have mem : T.axis (β ((δ ^ k) a.1)) ∈ U := by
      rwa [natural (Subgroup.zpow_mem _ hδ k) (preserves_iff.1 ((preserves_iff.2 fixes).zpow k)), push_zpow hδ, eq,
        S.zpow_mem]
    rw [add_comm, zpow_one_add, Perm.mul_apply] at between
    generalize (δ ^ k) a.1 = y at mem between
    by_contra outside
    have mem' : T.axis (β (δ y)) ∈ U := by rwa [step, S.apply_mem]
    have moves : T.axis (β y) ≠ T.axis (β (δ y)) := step y ▸ (S.forward _ mem).ne₁₂
    have out : T.axis (β c) ∉ U := fun h => right h hc
    have ne : y ≠ z ∧ y ≠ c := ⟨fun h => outside (h ▸ mem), fun h => out (h ▸ mem)⟩
    exact S.interval _ mem _ mem' _ outside _ out (.inl
      ⟨order (by by_picture [between, ne]) (ne_of_mem_of_not_mem mem outside)
        (ne_of_mem_of_not_mem mem' outside).symm moves.symm,
        order (by by_picture [between, ne]) (ne_of_mem_of_not_mem mem' out) (ne_of_mem_of_not_mem mem out).symm moves⟩)
  -- So if that axis crossed a translate, then `U` would overlap a translate.
  refine exists_isCurve_pow_eq hδ hyp fun η hη crosses => ?_
  have po := (IsLift.of_mem hη).preservesOrder
  have back := preserves_iff.1 (preserves_iff.2 (conjSet_eq_of_crosses hR hV hδ hη fixes crosses)).inv
  have side' (z : Cusp) : T.axis (β z) ∈ T.push η⁻¹ ⁻¹' U ↔ z ∉ leftOf (η * δ * η⁻¹) := by
    rw [mem_leftOf_conj po, ← side, natural (inv_mem hη) back, Set.mem_preimage]
  have mem := mul_mem (mul_mem hη hδ) (inv_mem hη)
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, d, hd⟩ :=
    (hyp.crosses_iff (T.isHyperbolic mem (crosses.symm.apply_ne mem))).1 crosses
  have pi := push_mem_pi (inv_mem hη)
  refine S.not_overlap _ (S.toIsUncrossed.preimage (pi_le_mod pi) (keeps _ pi))
    ⟨⟨T.axis (β d), ?_⟩, ⟨T.axis (β c), ?_⟩, ⟨T.axis (β b), ?_⟩, T.axis (β a), ?_⟩ <;> simpa only [side, side', not_not]

/-- `θ` is a power of a simple loop. -/
theorem exists_eq_zpow_push (few : FewCurves Λ) (hθ : θ ∈ T.pi) : ∃ (b : T.Circle) (k : ℤ), θ = b.push ^ k := by
  obtain ⟨x, hx, inside⟩ := S.meets
  obtain ⟨D, h⟩ | ⟨D, hD, h⟩ | ⟨D, hD, y, hy, lies, adjacent⟩ := fixes_or_nested_or_adjacent hθ x
  · exact ⟨D, Circle.exists_eq_zpow_push hθ h⟩
  · exact (S.not_nested few hθ hx inside hD h).elim
  have mem : y ∈ U := by rcases hy with rfl | rfl; exacts [inside, (S.rev_mem x hx).2 inside]
  have hU : D ∈ U := by
    by_contra outside
    have lies := lies.resolve_left (ne_of_mem_of_not_mem mem outside).symm
    refine S.interval y mem _ ((S.apply_mem y).2 mem) D outside _
      (mt (S.rev_mem D (few.walls_subset hx hD)).1 outside) ?_
    by_picture [back D, back (θ D), adjacent.2.1, lies, (Circle.nested_apply_iff (pi_le_mod hθ)).2 lies]
  obtain ⟨δ, hδ, eq, fixes⟩ := exists_push_eq D.isArc hθ (by simpa using adjacent)
  obtain ⟨τ, curve, n, rfl⟩ := S.exists_isCurve
    (fun p hp w hw => few.walls_subset hw (Circle.apply_mem_walls hp w.self_mem_walls))
    D.isArc (by simpa using hU) hδ eq fixes
  exact ⟨T.axis τ, n, by rw [← eq, push_pow curve.mem, curve.push_axis, zpow_natCast]⟩

/-- **A boundary line is a wall,** and `θ` is a non-zero power of the push along it. -/
theorem exists_wall (few : FewCurves Λ) (hθ : θ ∈ T.pi) :
    ∃ (b : T.Circle) (k : ℤ), k ≠ 0 ∧ θ = b.push ^ k ∧ U = b.side := by
  obtain ⟨x, -, inside⟩ := S.meets
  obtain ⟨b, k, neg, rfl⟩ : ∃ (b : T.Circle) (k : ℤ), k < 0 ∧ θ = b.push ^ k := by
    obtain ⟨b, k, rfl⟩ := S.exists_eq_zpow_push few hθ
    rcases lt_trichotomy k 0 with h | rfl | h
    exacts [⟨b, k, h, rfl⟩, by simpa using S.forward x inside, ⟨b.rev, -k, by omega, by simp [Circle.push_rev]⟩]
  have sub {z : T.Circle} (h : z ∈ U) : Ccw b z b.rev := by
    have forward : Ccw z (slide b k z) (slide b k (slide b k z)) := S.forward z h
    have ne : z ≠ b ∧ z ≠ b.rev := by constructor <;> rintro rfl <;> simp at forward
    by_contra left
    have right : Ccw b.rev z b := by by_picture [b.rev_ne, ne, left]
    have h₁ := ccw_slide_of_lt' right neg
    rw [slide_zero] at h₁
    rw [slide_slide] at forward
    by_picture [forward, h₁, ccw_slide_of_lt' right (by omega : k + k < k)]
  refine ⟨b, k, neg.ne, rfl, Set.ext fun z => ⟨sub, fun (left : Ccw _ _ _) => ?_⟩⟩
  obtain ⟨j, between⟩ := exists_slide_between (sub inside) left
  have mem (m : ℤ) : slide b (k * m) x ∈ U := by rw [slide, zpow_mul]; exact (S.zpow_mem m).2 inside
  have large : k * (|j| + 2) ≤ -1 * (|j| + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have := le_abs_self j
  have := neg_abs_le j
  by_contra outside
  refine S.interval _ (mem (|j| + 2)) _ (mem (-(|j| + 2))) z outside b (fun h => by simpa using sub h) ?_
  by_picture [between, ccw_slide_of_lt (sub inside) (by omega : k * (|j| + 2) < j),
    ccw_slide_of_lt (sub inside) (by rw [mul_neg]; omega : j + 1 < k * -(|j| + 2))]

end Sweeps

end Lines

end MappingClasses
