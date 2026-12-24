import MappingClasses.Closed.Pushing.Circle
import MappingClasses.Closed.Pushing.Flags
import MappingClasses.Curves.Beside

/-!
# The chains of an arc

Let `a` be a simple arc. Its lifts cut the angle at each cusp into *sectors*, which lie alternately on its left and on
its right. Walk along a lift, turn through one sector to the next lift, and go on in this way, always keeping the sector
on the same hand. The result is a *chain*, and these lifts are its *links*. A chain is one component of the boundary of
a region. Beside it runs the axis of a curve, and translation along that axis moves each link to the next.

The curve on the right of `a` is `T.beside a`, so the chain of `a` in the region on its left belongs to
`T.beside a.swap`.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable (T : Triangulation)

/-- The curve that runs beside the simple arc `a`, on its right. -/
def beside (a : Chord) : Perm Cusp := Classical.epsilon fun γ => T.RunsBeside γ a.1 ∧ γ a.1 = a.2

/-- The cusp that precedes `a` in the chain that bounds the region on its left. -/
def previous (a : Chord) : Cusp := T.beside a.swap a.1

/-- Seen from the beginning of `a`, the cusp `z` lies in the sector on the left of `a`. -/
def InSector (a : Chord) (z : Cusp) : Prop := Ccw a.1 a.2 z ∧ Ccw a.1 z (T.previous a)

variable {T} {T' : Triangulation} {a b c : Chord} {β γ φ : Perm Cusp} {p q z : Cusp}

/-! ## A chain and its axis -/

namespace RunsBeside

variable (h : T.RunsBeside γ p)
include h

theorem zpow_apply (k : ℤ) : T.RunsBeside γ ((γ ^ k) p) := by
  have := h.conj (.of_mem (zpow_mem h.mem k))
  rwa [(Commute.zpow_self γ k).mul_inv_cancel] at this

omit h in
private theorem zpow_smul_link (k : ℤ) : γ ^ k • (p, γ p) = ((γ ^ k) p, γ ((γ ^ k) p)) := by
  rw [smul_chord, ← Perm.mul_apply γ, (Commute.self_zpow γ k).eq]
  rfl

/-- A cusp on the left of the axis belongs to the chain or lies beyond one of its links. -/
theorem eq_or_beyond (hγ : IsHyperbolic γ) (hz : z ∈ leftOf γ) :
    ∃ k : ℤ, z = (γ ^ k) p ∨ Ccw ((γ ^ k) p) (γ ((γ ^ k) p)) z := by
  obtain ⟨y, hy⟩ := hγ.inv.exists_left
  obtain ⟨k, ⟨low, high⟩, -⟩ :=
    hγ.inv.existsUnique_floor hy (y := p) (z := z) (by simp [hγ.mem_leftOf_inv, h.mem_leftOf])
    (by simpa [hγ.mem_leftOf_inv])
  rw [inv_zpow'] at low high
  by_cases eq : z = (γ ^ (-k)) p
  · exact ⟨-k, .inl eq⟩
  refine ⟨-(k + 1), .inr ?_⟩
  rw [← Perm.mul_apply γ, ← zpow_one_add, show 1 + -(k + 1) = -k by omega]
  by_picture [low, high, eq]

/-- The only simple chords between the chain and the axis are the links of the chain. -/
theorem exists_swap_eq (hγ : IsHyperbolic γ) (hb : T.IsArc b) (h₁ : b.1 ∈ leftOf γ) (h₂ : b.2 ∈ leftOf γ)
    (right : ∀ k : ℤ, ¬ OnLeft (γ ^ k • (p, γ p)) b) : ∃ k : ℤ, b.swap = γ ^ k • (p, γ p) := by
  obtain ⟨x, z⟩ := b
  simp only [zpow_smul_link] at right ⊢
  obtain ⟨k, hk⟩ := h.eq_or_beyond hγ h₁
  obtain rfl : x = (γ ^ k) p := hk.resolve_right fun left => right k (.inl left)
  have back : (γ ^ (-1 + k)) p = γ⁻¹ ((γ ^ k) p) := by rw [zpow_add, zpow_neg_one, Perm.mul_apply]
  have forth (x : Cusp) : γ (γ⁻¹ x) = x := by simp
  have before := right (-1 + k)
  have after := right k
  refine ⟨-1 + k, ?_⟩
  rw [back, forth] at before ⊢
  have outside := fun inside => (h.zpow_apply k).notMem_leftOf hb inside h₂
  refine Prod.ext ?_ rfl
  dsimp only [OnLeft, Prod.swap] at before after ⊢
  by_picture [(h.zpow_apply k).ccw, hb.ne, before, after, outside]

/-- Two chains along one axis are equal or cross. -/
theorem exists_eq_of_apart (hγ : IsHyperbolic γ) (hq : q ∈ leftOf γ) (apart : T.Apart (q, γ q) (p, γ p)) :
    ∃ k : ℤ, (q, γ q) = γ ^ k • (p, γ p) := by
  obtain ⟨k, hk⟩ := h.eq_or_beyond hγ hq
  refine ⟨k, ?_⟩
  rw [zpow_smul_link, hk.resolve_right fun beyond => ?_]
  have unlinked := (apart.congr (.refl _) (sameArc_smul (zpow_mem h.mem k) _)).not_linked
  have turn := ((h.zpow_apply k).zpow_apply 1).ccw
  rw [zpow_smul_link] at unlinked
  rw [zpow_one, ← Perm.mul_apply γ⁻¹, inv_mul_cancel, Perm.one_apply] at turn
  by_picture [turn, beyond, hγ.preservesOrder beyond, unlinked]

end RunsBeside

/-! ## The lifts of one arc -/

theorem IsArc.lifted (ha : T.IsArc a) : T.IsLiftedSystem (T.arcs {a}) := ha.isArcSystem.lifted

theorem self_mem_arcs (a : Chord) : a ∈ T.arcs {a} := subset_arcs rfl

theorem IsArc.of_mem_arcs (ha : T.IsArc a) (hb : b ∈ T.arcs {a}) : T.IsArc b := ha.lifted.isArcSystem.isArc hb

variable [T.IsClosed] {x y : T.Circle}

theorem IsArc.mem_arcs_iff_point (ha : T.IsArc a) (hb : T.IsArc b) :
    b ∈ T.arcs {a} ↔ T.point b = T.point a ∨ T.point b = (T.point a).rev := by
  rw [← ha.point_swap, eq_comm, point_eq_point_iff ha hb, eq_comm, point_eq_point_iff ha.swap hb]
  simp [arcs]

/-! ## The curve beside an arc -/

private theorem beside_spec (ha : T.IsArc a) : T.RunsBeside (T.beside a) a.1 ∧ T.beside a a.1 = a.2 := by
  obtain ⟨δ, hδ, eq⟩ := T.exists_deck_apply a.1 a.2
  exact Classical.epsilon_spec (p := fun γ => T.RunsBeside γ a.1 ∧ γ a.1 = a.2)
    (eq ▸ IsArc.exists_runsBeside (eq ▸ ha) hδ)

theorem IsArc.runsBeside (ha : T.IsArc a) : T.RunsBeside (T.beside a) a.1 := (beside_spec ha).1

theorem IsArc.beside_apply (ha : T.IsArc a) : T.beside a a.1 = a.2 := (beside_spec ha).2

theorem IsArc.beside_mem (ha : T.IsArc a) : T.beside a ∈ T.deck := ha.runsBeside.mem

theorem RunsBeside.beside_eq {p : Cusp} (h : T.RunsBeside γ p) : T.beside (p, γ p) = γ :=
  h.isArc.runsBeside.unique h h.isArc.beside_apply

theorem IsArc.beside_smul (ha : T.IsArc a) (hφ : IsLift T T' φ) : T'.beside (φ • a) = φ * T.beside a * φ⁻¹ := by
  have := hφ.isClosed
  simpa [ha.beside_apply, smul_chord] using (ha.runsBeside.conj hφ).beside_eq

theorem IsArc.beside_zpow_smul (ha : T.IsArc a) (k : ℤ) : T.beside (T.beside a ^ k • a) = T.beside a := by
  rw [ha.beside_smul (.of_mem (zpow_mem ha.beside_mem k)), (Commute.zpow_self _ k).mul_inv_cancel]

/-- Up to direction, the curves on the two sides of an arc differ by the loop around the puncture. -/
theorem IsArc.beside_swap (ha : T.IsArc a) : T.beside a.swap = T.loop a.1 * (T.beside a)⁻¹ := by
  have := ha.runsBeside.reverse.beside_eq
  rwa [← Perm.mul_apply, mul_inv_rev, inv_inv, inv_mul_cancel_right, loop_apply_self, ha.beside_apply] at this

/-- The path beside an arc is a curve. It does not bound a punctured disc, since another lift of the arc would have to
begin at the puncture inside. -/
theorem IsArc.isCurve_beside (ha : T.IsArc a) : T.IsCurve (T.beside a) := by
  have h := ha.runsBeside
  generalize T.beside a = γ, a.1 = p at h
  refine h.isCurve fun z fixed => ?_
  have inv : γ⁻¹ = T.loop z := by rw [h.eq_loop_inv fixed, inv_inv]
  have ne : p ≠ z := by rintro rfl; exact h.isArc.ne fixed.symm
  have after := inv ▸ T.ccw_loop ne
  have before : Ccw z (γ p) p := by simpa [fixed] using preservesOrder_of_mem h.mem after
  obtain ⟨s, arc, eq, low, high⟩ := (T.point (γ p, p)).exists_lift ne
  have same := (point_eq_point_iff h.isArc.swap arc).1 eq.symm
  have unlinked := h.isArc.apart.swap_left.congr same (.refl _) γ⁻¹ (inv_mem h.mem)
  rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply] at unlinked
  obtain rfl : s = p := by rw [← inv] at high; by_picture [low, high, unlinked]
  have within : T.WithinTurn s (γ⁻¹ s) z := by by_picture [before, after, h.ccw_loop]
  exact before.ne₁₂ (within.eq_of_sameArc ⟨.inr h.ccw, h.ccw_loop⟩ same.swap.symm)

/-- Lifts that run beside the same axis belong to the same chain. -/
theorem IsArc.exists_zpow_smul_eq (ha : T.IsArc a) (hb : T.IsArc b) (apart : T.Apart b a)
    (eq : T.beside b = T.beside a) :
    ∃ k : ℤ, b = T.beside a ^ k • a := by
  have := ha.runsBeside.exists_eq_of_apart ha.isCurve_beside.isHyperbolic (eq ▸ hb.runsBeside.mem_leftOf)
  rw [ha.beside_apply, show T.beside a b.1 = b.2 from eq ▸ hb.beside_apply] at this
  exact this apart

/-! ## Sectors -/

theorem IsArc.beside_swap_smul (ha : T.IsArc a) : T.beside a.swap • a = (T.previous a, a.1) :=
  Prod.ext rfl ha.swap.beside_apply

theorem IsArc.sameArc_previous (ha : T.IsArc a) : T.SameArc a (T.previous a, a.1) :=
  ha.beside_swap_smul ▸ sameArc_smul ha.swap.beside_mem a

theorem IsArc.previous (ha : T.IsArc a) : T.IsArc (a.1, T.previous a) := (ha.congr ha.sameArc_previous).swap

theorem IsArc.point_previous (ha : T.IsArc a) : T.point (a.1, T.previous a) = (T.point a).rev :=
  ha.sameArc_previous.swap.point_eq.symm.trans ha.point_swap

theorem IsArc.runsBeside_swap (ha : T.IsArc a) : T.RunsBeside (T.beside a.swap) a.1 := by
  have := ha.swap.runsBeside.zpow_apply 1
  rwa [zpow_one, ha.swap.beside_apply] at this

theorem IsArc.inv_beside_swap_apply (ha : T.IsArc a) : (T.beside a.swap)⁻¹ a.1 = a.2 :=
  Perm.inv_eq_iff_eq.2 ha.swap.beside_apply.symm

theorem IsArc.ccw_previous (ha : T.IsArc a) : Ccw a.1 a.2 (T.previous a) :=
  ha.inv_beside_swap_apply ▸ ha.runsBeside_swap.ccw

theorem IsArc.ccw_previous_loop (ha : T.IsArc a) : Ccw a.1 (T.previous a) (T.loop a.1 a.2) :=
  ha.inv_beside_swap_apply ▸ ha.runsBeside_swap.ccw_loop

/-- Two sectors make up a full turn. -/
theorem IsArc.previous_previous (ha : T.IsArc a) : T.previous (a.1, T.previous a) = T.loop a.1 a.2 := by
  rw [Triangulation.previous, ha.previous.beside_swap, Triangulation.previous, ha.runsBeside_swap.beside_eq,
    Perm.mul_apply, ha.inv_beside_swap_apply]

theorem WithinTurn.inSector_or (h : T.WithinTurn p q z) (ha : T.IsArc (p, q)) :
    (z = q ∨ T.InSector (p, q) z) ∨ z = T.previous (p, q) ∨ T.InSector (p, T.previous (p, q)) z := by
  simp only [InSector, ha.previous_previous]
  by_picture [h, ha.ccw_previous]

theorem InSector.mem_side (h : T.InSector a z) (ha : T.IsArc a) (hz : T.IsArc (a.1, z)) :
    T.point (a.1, z) ∈ (T.point a).side :=
  show Ccw _ _ _ from ha.point_previous ▸ ccw_point ha hz ha.previous h.1 h.2 ha.ccw_previous_loop

theorem InSector.notMem_arcs (h : T.InSector b z) (ha : T.IsArc a) (hb : b ∈ T.arcs {a}) : (b.1, z) ∉ T.arcs {a} :=
  fun hz => by
  have side : Ccw _ _ _ := h.mem_side (ha.of_mem_arcs hb) (ha.of_mem_arcs hz)
  rcases (ha.mem_arcs_iff_point (ha.of_mem_arcs hb)).1 hb with eq | eq <;>
    rcases (ha.mem_arcs_iff_point (ha.of_mem_arcs hz)).1 hz with eq' | eq' <;>
    simp [eq, eq', not_ccw_self_left, not_ccw_self_right] at side

theorem InSector.notMem_leftOf (h : T.InSector a z) (ha : T.IsArc a) (hz : T.IsArc (a.1, z)) :
    z ∉ leftOf (T.beside a.swap) :=
  ha.runsBeside_swap.notMem_leftOf hz (ha.inv_beside_swap_apply ▸ show Ccw a.2 z (T.previous a) by by_picture [h])

theorem WithinTurn.inSector (h : T.WithinTurn p q z) (ha : T.IsArc (p, q)) (hz : T.IsArc (p, z))
    (side : T.point (p, z) ∈ (T.point (p, q)).side) : T.InSector (p, q) z := by
  rcases h.inSector_or ha with (rfl | first) | rfl | second
  · exact absurd side not_ccw_self_left
  · exact first
  · exact absurd (ha.point_previous ▸ side) not_ccw_self_right
  · have other : Ccw _ _ _ := second.mem_side ha.previous hz
    rw [ha.point_previous, Circle.rev_rev] at other
    exact absurd side.rotate.rotate other.asymm

/-- Every arc on the left of `a` has a lift in the sector of `a`. -/
theorem IsArc.exists_inSector (ha : T.IsArc a) (side : y ∈ (T.point a).side) :
    ∃ z, T.IsArc (a.1, z) ∧ T.point (a.1, z) = y ∧ T.InSector a z := by
  obtain ⟨z, hz, rfl, within⟩ := y.exists_lift ha.ne.symm
  exact ⟨z, hz, rfl, WithinTurn.inSector within ha hz side⟩

theorem Circle.exists_lift_before (x : T.Circle) (ne : z ≠ p) :
    ∃ q, T.IsArc (p, q) ∧ T.point (p, q) = x ∧ T.WithinTurn p q z := by
  obtain ⟨q, hq, rfl, -⟩ := x.exists_lift ne
  obtain ⟨γ, hγ, fixed, within⟩ := T.exists_withinTurn (p := p) hq.ne.symm ne
  obtain ⟨q, rfl⟩ := γ.surjective q
  have same : T.SameArc (p, q) (p, γ q) := ⟨γ, hγ, fixed, rfl⟩
  have comm : T.loop p (γ q) = γ (T.loop p q) := by simpa [fixed] using congrArg (· (γ q)) (loop_deck_apply hγ p)
  refine ⟨q, hq.congr same.symm, same.point_eq, ?_⟩
  simpa [WithinTurn, comm, ccw_apply_iff_of_apply_eq hγ fixed] using within

/-- Every direction lies along a lift or in a sector. -/
theorem IsArc.exists_sector (ha : T.IsArc a) (ne : z ≠ p) :
    ∃ q, (p, q) ∈ T.arcs {a} ∧ (z = q ∨ T.InSector (p, q) z) := by
  obtain ⟨q, hq, eq, within⟩ := (T.point a).exists_lift_before ne
  have mem := (ha.mem_arcs_iff_point hq).2 (.inl eq)
  exact (within.inSector_or hq).elim (⟨q, mem, ·⟩) (⟨_, swap_mem_arcs (hq.sameArc_previous.mem_arcs mem), ·⟩)

/-! ## A chain bounds one region -/

theorem InSector.sameRegion (h : T.InSector b z) (ha : T.IsArc a) (hb : b ∈ T.arcs {a}) :
    SameRegion (T.arcs {a}) b (b.1, z) :=
  ha.lifted.sameRegion_turn h.1 fun w hw between => InSector.notMem_arcs (by by_picture [h, between]) ha hb hw

theorem IsArc.sameRegion_previous (ha : T.IsArc a) (hb : b ∈ T.arcs {a}) :
    SameRegion (T.arcs {a}) (T.previous b, b.1) b :=
  have arc := ha.of_mem_arcs hb
  ha.lifted.sameRegion_corner arc.ccw_previous.rotate.rotate (ha.lifted.not_linked (arc.sameArc_previous.mem_arcs hb))
    fun w hw between => InSector.notMem_arcs (by by_picture [arc.ccw_previous, between]) ha hb hw

/-- The deck transformations that keep the region of a flag. They form the fundamental group of a piece. -/
def IsArc.regionGroup (ha : T.IsArc a) (b : Chord) : Subgroup (Perm Cusp) where
  carrier := {γ | γ ∈ T.deck ∧ SameRegion (T.arcs {a}) b (γ • b)}
  one_mem' := ⟨one_mem _, .refl _⟩
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, h.2.trans (ha.lifted.sameRegion_smul h'.2 h.1)⟩
  inv_mem' {γ} h := ⟨inv_mem h.1, by simpa only [inv_smul_smul] using ha.lifted.sameRegion_smul h.2.symm (inv_mem h.1)⟩

theorem IsArc.beside_swap_mem_regionGroup (ha : T.IsArc a) (hb : b ∈ T.arcs {a}) : T.beside b.swap ∈ ha.regionGroup b :=
  ⟨(ha.of_mem_arcs hb).swap.beside_mem, (ha.of_mem_arcs hb).beside_swap_smul ▸ (ha.sameRegion_previous hb).symm⟩

end Triangulation

end MappingClasses
