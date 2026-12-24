import MappingClasses.Closed.Pushing.PushOffs

/-!
# Sliding the puncture along an arc

The push along a simple arc `a` is the product of opposite twists about the two curves beside it. We call this product
`T.slide a` until `Birman` has identified it with `Circle.push`. For each region between the lifts of `a` it has a lift
that is the identity far inside that region, and moves every corner of the region one step back along its chain. The
lifts for two neighbouring regions differ by a loop around a cusp.

From this we read off how the push moves the circle. An arc that begins on the left of `a` ends beyond some chain of the
region. Seen from its beginning, each push carries it beyond the next translate of that chain, so it tends to `a`. A
*period* is one step along the chain of `a`.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable (T : Triangulation)

/-- The product of opposite twists about the curves beside `a`. -/
def slide (a : Chord) : Perm T.Circle := T.act (multitwist (T.pushOffs a) (T.pushTwists a))

/-- Its lift for the region on the left of the lift `b` of `a`. -/
def slideOn (a b : Chord) : Perm Cusp :=
  T.beside b.swap ^ T.pushTwists a (T.beside b.swap) * (twistShift (T.pushOffs a) (T.pushTwists a) ⊤ b.1)⁻¹ *
    multitwist (T.pushOffs a) (T.pushTwists a)

variable {T} [T.IsClosed] {a b c : Chord} {γ φ : Perm Cusp} {z w : Cusp}

namespace IsArc

variable (ha : T.IsArc a)
include ha

theorem slide_swap : T.slide a.swap = (T.slide a)⁻¹ := by
  have h := ha.isTwisting_pushTwists
  have h' : T.IsTwisting (T.pushOffs a) (T.pushTwists a.swap) :=
    pushOffs_swap (T := T) a ▸ ha.swap.isTwisting_pushTwists
  rw [slide, slide, ← act_inv h.isLift, ← zpow_neg_one, h.multitwist_zpow, pushOffs_swap,
    h'.multitwist_congr (d' := fun β => -1 * T.pushTwists a β) h.isCurveSystem (fun _ => id)
      (fun β hβ => (ha.pushTwists_swap hβ).symm) fun _ h h' => absurd h h']

theorem slide_smul (hφ : IsLift T T φ) : T.slide (φ • a) = T.act φ * T.slide a * (T.act φ)⁻¹ := by
  have h := ha.isTwisting_pushTwists
  have h' := (ha.map hφ).isTwisting_pushTwists
  have image {a} (ha : T.IsArc a) (γ) : φ * γ * φ⁻¹ ∈ T.saturate {T.beside (φ • a)} ↔ γ ∈ T.saturate {T.beside a} := by
    rw [← conj_mem_conjSet (φ := φ) (γ := γ), conjSet_saturate hφ, ha.beside_smul hφ]
    congr! 2
    ext β
    simp [mem_conjSet, eq_mul_inv_iff_mul_eq, mul_assoc φ⁻¹, inv_mul_eq_iff_eq_mul]
  have := h.conjugates (R' := T.pushOffs (φ • a)) (d' := T.pushTwists (φ • a)) hφ
    (fun γ => by rw [mem_pushOffs_iff, mem_pushOffs_iff]; exact or_congr (image ha γ) (image ha.swap γ))
    fun γ _ => pushTwists_congr (image ha γ)
  rw [slide, slide, ← (act_eq_act_iff (hφ.conj h.isLift) h'.isLift).2 this.mem, act_mul (hφ.mul h.isLift) hφ.inv,
    act_mul hφ h.isLift, act_inv hφ]

theorem slide_congr (same : T.SameArc a b) : T.slide b = T.slide a := by
  obtain ⟨γ, hγ, rfl⟩ := sameArc_iff.1 same
  rw [ha.slide_smul (.of_mem hγ), act_of_mem hγ, one_mul, inv_one, mul_one]

/-! ## The lift for a region -/

private theorem shift_mem (hb : b ∈ T.arcs {a}) (k : ℤ) :
    T.beside b.swap ^ k * (twistShift (T.pushOffs a) (T.pushTwists a) ⊤ b.1)⁻¹ ∈ T.deck :=
  mul_mem (zpow_mem (ha.of_mem_arcs hb).swap.beside_mem _) (inv_mem (ha.isTwisting_pushTwists.twistShift_mem _ _))

theorem isLift_slideOn (hb : b ∈ T.arcs {a}) : IsLift T T (T.slideOn a b) :=
  ha.isTwisting_pushTwists.isLift.deck_mul (ha.shift_mem hb _)

theorem act_slideOn (hb : b ∈ T.arcs {a}) : T.act (T.slideOn a b) = T.slide a :=
  act_deck_mul (ha.shift_mem hb _) ha.isTwisting_pushTwists.isLift

theorem slideOn_congr (hb : b ∈ T.arcs {a}) (hc : c ∈ T.arcs {a}) (same : SameRegion (T.arcs {a}) b c) :
    T.slideOn a b = T.slideOn a c := by
  have h := ha.isTwisting_pushTwists
  simp [slideOn, ← h.twistShift_mul ⊤ b.1 c.1, ha.twistShift_eq hb hc same h, mul_assoc]

theorem slideOn_smul (hb : b ∈ T.arcs {a}) (hγ : γ ∈ T.deck) : T.slideOn a (γ • b) = γ * T.slideOn a b * γ⁻¹ := by
  have h := ha.isTwisting_pushTwists
  have curve : T.beside (γ • b).swap = _ := (ha.of_mem_arcs hb).swap.beside_smul (.of_mem hγ)
  rw [slideOn, slideOn, curve, h.conj _ (ha.beside_mem_pushOffs (swap_mem_arcs hb)) γ hγ, conj_zpow,
    ← h.twistShift_mul ⊤ (γ ⊤), smul_chord, h.twistShift_deck hγ, eq_mul_inv_of_mul_eq (h.multitwist_conj hγ).symm]
  simp [mul_assoc]

private theorem twistShift_snd (hb : b ∈ T.arcs {a}) :
    twistShift (T.pushOffs a) (T.pushTwists a) ⊤ b.2 = twistShift (T.pushOffs a) (T.pushTwists a) ⊤ b.1 := by
  rw [← ha.isTwisting_pushTwists.twistShift_mul ⊤ b.1 b.2,
    twistShift_eq_one (x := b.1) fun β hβ => not_not_intro ((ha.avoids_of_mem_pushOffs hβ).iff hb), mul_one]

/-- Across a lift of `a`, the lift of the push changes by the loop at its beginning. -/
theorem slideOn_swap (same : T.SameArc a b) : T.slideOn a b.swap = (T.loop b.1)⁻¹ * T.slideOn a b := by
  rw [slideOn, slideOn, ha.pushTwists_beside_swap same, Prod.swap_swap, ha.pushTwists_beside same,
    (ha.congr same).beside_swap, Prod.fst_swap, ha.twistShift_snd (same.mem_arcs (self_mem_arcs a))]
  simp [mul_assoc]

/-- The corners of the region on the left move one step back. -/
theorem slideOn_smul_self (same : T.SameArc a b) : T.slideOn a b • b = (T.previous b, b.1) := by
  rw [← (ha.congr same).beside_swap_smul]
  simp [slideOn, smul_chord, ha.pushTwists_beside_swap same, ha.isTwisting_pushTwists.multitwist_apply,
    ha.twistShift_snd (same.mem_arcs (self_mem_arcs a))]

theorem commute_slideOn (hγ : γ ∈ ha.regionGroup a) : Commute γ (T.slideOn a a) :=
  mul_inv_eq_iff_eq_mul.1 ((ha.slideOn_smul (self_mem_arcs a) hγ.1).symm.trans
    (ha.slideOn_congr (self_mem_arcs a) (ha.lifted.apply_mem hγ.1 (self_mem_arcs a)) hγ.2).symm)

/-- These lifts act trivially on the fundamental group of the closed surface. -/
theorem slideOn_conj (hγ : γ ∈ T.deck) : T.slideOn a a * γ * (T.slideOn a a)⁻¹ * γ⁻¹ ∈ T.contractible := by
  suffices T.slideOn a a * (T.slideOn a (γ • a))⁻¹ ∈ T.contractible by
    rw [ha.slideOn_smul (self_mem_arcs a) hγ] at this
    simpa [mul_assoc] using this
  have across {b} (same : T.SameArc a b) :
      T.slideOn a a * (T.slideOn a b.swap)⁻¹ ∈ T.contractible ↔ T.slideOn a a * (T.slideOn a b)⁻¹ ∈ T.contractible := by
    rw [ha.slideOn_swap same, mul_inv_rev, inv_inv, ← mul_assoc,
      Subgroup.mul_mem_cancel_right _ (T.loop_mem_contractible _)]
  refine ha.lifted.induction (P := fun b => T.slideOn a a * (T.slideOn a b)⁻¹ ∈ T.contractible) (self_mem_arcs a)
    (by simp) ?_ (fun b hb c hc same => ha.slideOn_congr hb hc same ▸ id) (ha.lifted.apply_mem hγ (self_mem_arcs a))
  rintro b ⟨_, rfl, same | same⟩
  exacts [(across same).2, (across same.swap).1]

/-! ## The action on the circle -/

/-- The lift for a region moves an arc that leaves the region by less than one period. -/
private theorem ccw_pow_slideOn (hz : T.IsArc (a.1, z)) (sector : T.InSector a z) (n : ℕ) :
    Ccw a.1 ((T.beside a.swap)⁻¹ ((T.slideOn a a ^ n) z)) z := by
  have self := self_mem_arcs (T := T) a
  obtain ⟨c, hc, same, z_left⟩ := ha.exists_mem_leftOf_beside z
  have arc := ha.of_mem_arcs hc
  have hα := arc.swap.isCurve_beside
  have hβ := ha.swap.isCurve_beside
  have z_right := sector.notMem_leftOf ha hz
  have ne : T.beside a.swap ≠ T.beside c.swap := fun eq => z_right (eq ▸ z_left)
  -- The image of `z` stays beyond the curve of `c`, whereas one period carries every point out of there.
  have stays : (T.slideOn a a ^ n) z ∈ leftOf (T.beside c.swap) := by
    have mem := ha.beside_swap_mem_regionGroup hc
    have comm := ha.commute_slideOn ⟨mem.1, (same.trans mem.2).trans (ha.lifted.sameRegion_smul same.symm mem.1)⟩
    have := (apply_mem_leftOf_conj ((ha.isLift_slideOn self).pow n).preservesOrder).2 z_left
    rwa [(comm.pow_right n).symm.mul_inv_cancel] at this
  generalize (T.slideOn a a ^ n) z = w at stays
  have leaves : (T.beside a.swap)⁻¹ w ∉ leftOf (T.beside c.swap) := fun left =>
    ha.apply_notMem_leftOf_beside self hc same ne left (by simpa using stays)
  have a_right : a.1 ∉ leftOf (T.beside c.swap) := fun left => ne (ha.beside_swap_eq hc self same.symm left)
  have back := hβ.isHyperbolic.ccw_right (y := (T.beside a.swap)⁻¹ w) ha.runsBeside_swap.mem_leftOf fun left =>
    ne (ha.beside_swap_eq_of_mem_leftOf self hc same (by simpa using hβ.isHyperbolic.apply_mem_leftOf.2 left) stays)
  have moved : (T.beside a.swap)⁻¹ w ≠ z := fun eq => leaves (eq ▸ z_left)
  rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at back
  by_picture [back, hz.ne, moved, hα.isHyperbolic.not_linked z_left stays a_right leaves]

/-- After `n + 1` pushes, an arc on the left has moved back by more than `n` periods. -/
private theorem ccw_pow_slide_of_le (hz : T.IsArc (a.1, z)) (hw : T.IsArc (a.1, w)) (sector : T.InSector a z)
    (sector' : T.InSector a w) {n : ℕ} (le : ¬ Ccw a.1 w (((T.beside a.swap)⁻¹ ^ n) z)) :
    Ccw (T.point a) ((T.slide a ^ (n + 1)) (T.point (a.1, z))) (T.point (a.1, w)) := by
  have self := self_mem_arcs (T := T) a
  have keeps := inv_mem (ha.beside_swap_mem_regionGroup self)
  have lift := (ha.isLift_slideOn self).deck_mul keeps.1
  have hβ := ha.swap.isCurve_beside.isHyperbolic
  have comm := ha.commute_slideOn keeps
  -- Combined with one period, the lift of the push fixes the chord `a`, so we can read off its action at `a.1`.
  have fixes : (T.beside a.swap)⁻¹ * T.slideOn a a ∈ MulAction.stabilizer (Perm Cusp) a := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, ha.slideOn_smul_self (.refl a), ← ha.beside_swap_smul, inv_smul_smul]
  obtain ⟨fst, snd⟩ := Prod.ext_iff.1 (smul_chord .. ▸ MulAction.mem_stabilizer_iff.1 (pow_mem fixes (n + 1)))
  dsimp only at fst snd
  have arc := hz.map (lift.pow (n + 1))
  have low := (lift.pow (n + 1)).ccw sector.1
  rw [← ha.act_slideOn self, ← act_deck_mul keeps.1 (ha.isLift_slideOn self), ← act_pow lift, act_point (lift.pow _) hz]
  rw [smul_chord, fst] at arc ⊢
  rw [fst, snd] at low
  refine ccw_point ha arc hw low ?_ (sector'.2.trans ha.ccw_previous_loop)
  have moved := hβ.inv.preservesOrder.pow n (ha.ccw_pow_slideOn hz sector (n + 1))
  have right := sector.notMem_leftOf ha hz
  have side (x) : ((T.beside a.swap)⁻¹ ^ n) x ∈ leftOf (T.beside a.swap) ↔ x ∈ leftOf (T.beside a.swap) := by
    simpa using hβ.zpow_apply_mem_leftOf (x := x) (-n)
  have right' := mt (apply_mem_leftOf_conj (lift.pow (n + 1)).preservesOrder).1 right
  rw [(Commute.inv_left_iff.1 (((Commute.refl _).mul_right comm).pow_right (n + 1))).symm.mul_inv_cancel] at right'
  have split : (((T.beside a.swap)⁻¹ * T.slideOn a a) ^ (n + 1)) z =
      ((T.beside a.swap)⁻¹ ^ n) ((T.beside a.swap)⁻¹ ((T.slideOn a a ^ (n + 1)) z)) := by
    rw [comm.mul_pow, pow_succ (T.beside a.swap)⁻¹]; rfl
  rw [← split] at moved
  have left := ha.runsBeside_swap.mem_leftOf
  have ne : ((T.beside a.swap)⁻¹ ^ n) z ≠ a.1 := fun eq => right ((side z).1 (eq ▸ left))
  dsimp only
  by_picture [moved, low.ne₁₃, ne, hβ.not_linked left ((side _).2 left) right' (mt (side z).1 right), le, hw.ne]

/-- A push moves the points on its left towards the arc. -/
theorem ccw_slide {y : T.Circle} (hy : y ∈ (T.point a).side) : Ccw (T.point a) (T.slide a y) y := by
  obtain ⟨z, hz, rfl, sector⟩ := ha.exists_inSector hy
  simpa using ha.ccw_pow_slide_of_le hz hz sector sector (n := 0) not_ccw_self_right

/-- Enough pushes take any point on the left past any other. The bound holds because one arc can be many periods ahead
of another only if it crosses it about as often. -/
theorem ccw_pow_slide {y y' : T.Circle} (hy : y ∈ (T.point a).side) (hy' : y' ∈ (T.point a).side) {n : ℕ}
    (large : T.arcInter y'.chord y.chord + 3 ≤ n) : Ccw (T.point a) ((T.slide a ^ n) y) y' := by
  obtain ⟨z, hz, rfl, sector⟩ := ha.exists_inSector hy
  obtain ⟨w, hw, rfl, sector'⟩ := ha.exists_inSector hy'
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  rw [← arcInter_congr hw.sameArc_point hz.sameArc_point] at large
  refine ha.ccw_pow_slide_of_le hz hw sector sector' fun ahead => ?_
  have hβ := ha.swap.isCurve_beside.isHyperbolic
  have hγ := hβ.inv
  have mem := inv_mem ha.swap.beside_mem
  have z_left := hβ.mem_leftOf_inv.2 (sector.notMem_leftOf ha hz)
  have w_left := hβ.mem_leftOf_inv.2 (sector'.notMem_leftOf ha hw)
  have right : a.1 ∉ leftOf (T.beside a.swap)⁻¹ := fun h => hβ.mem_leftOf_inv.1 h ha.runsBeside_swap.mem_leftOf
  generalize (T.beside a.swap)⁻¹ = γ at hγ mem z_left w_left right ahead
  -- Otherwise `n` translates of the arc to `z` would cross the arc to `w`.
  have : n ≤ T.arcInter (a.1, w) (a.1, z) := by
    refine Set.le_ncard_of_inj_on_range (fun k => γ ^ ((k : ℤ) + 1)) (fun k hk => ⟨zpow_mem mem _, ?_⟩)
      (fun i _ j _ eq => by have := hγ.zpow_injective eq; omega) (T.finite_crossers _ _)
    have lt : (k : ℤ) + 1 < (n + 1 : ℕ) := by omega
    have before := (hγ.ccw_zpow_left z_left right).2 lt
    have after := (hγ.ccw_zpow_right w_left right (i := 0) (j := (k : ℤ) + 1)).2 (by omega)
    rw [zpow_natCast] at before
    rw [zpow_zero, Perm.one_apply] at after
    dsimp only
    by_picture [ahead.trans before, after]
  omega

end IsArc

end Triangulation

end MappingClasses
