import MappingClasses.Closed.Pushing.Chains
import MappingClasses.Curves.Regions
import MappingClasses.Arcs.Frames
import MappingClasses.Gluing.Twists

/-!
# The two curves beside an arc

A simple arc can be pushed off the puncture to either side. The two curves that result, its *push-offs*, form the
paper's `Γ(ℓ)`. They are different, since an annulus between them would leave room for only three disjoint arcs, and the
surface would be a torus.

Two sides of a region of the arc belong to one chain, or else exactly two lifts of these curves lie between them. This
tells us how any product of twists about the two curves moves the sides (`IsArc.twistShift_eq`).
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable (T : Triangulation)

/-- The system `Γ(ℓ)` of the two curves beside an arc. -/
def pushOffs (a : Chord) : Set (Perm Cusp) := T.saturate {T.beside a, T.beside a.swap}

/-- The axis of `γ` crosses no lift of the arc `a`. -/
def Avoids (γ : Perm Cusp) (a : Chord) : Prop := ∀ δ ∈ T.deck, ¬ Separates γ (δ a.1) (δ a.2)

open Classical in
/-- A push twists forwards on the left of the arc, and backwards on its right. -/
def pushTwists (a : Chord) (β : Perm Cusp) : ℤ := if β ∈ T.saturate {T.beside a} then -1 else 1

variable {T} {T' : Triangulation} {a b c e : Chord} {β γ φ : Perm Cusp}

theorem avoids_iff_forall_mem_arcs : T.Avoids γ a ↔ ∀ b ∈ T.arcs {a}, (b.1 ∈ leftOf γ ↔ b.2 ∈ leftOf γ) := by
  refine ⟨fun h b => ?_, fun h δ hδ => not_not_intro (h _ ((sameArc_smul hδ a).mem_arcs (self_mem_arcs a)))⟩
  rintro ⟨_, rfl, ⟨δ, hδ, h₁, h₂⟩ | ⟨δ, hδ, h₁, h₂⟩⟩ <;> rw [← h₁, ← h₂]
  exacts [not_not.1 (h δ hδ), (not_not.1 (h δ hδ)).symm]

theorem Avoids.iff (h : T.Avoids γ a) (hb : b ∈ T.arcs {a}) : b.1 ∈ leftOf γ ↔ b.2 ∈ leftOf γ :=
  avoids_iff_forall_mem_arcs.1 h b hb

theorem Avoids.inv (h : T.Avoids γ a) (hγ : IsHyperbolic γ) : T.Avoids γ⁻¹ a :=
  avoids_iff_forall_mem_arcs.2 fun b hb => by rw [hγ.mem_leftOf_inv, hγ.mem_leftOf_inv, h.iff hb]

theorem Avoids.congr (h : T.Avoids γ a) (same : T.SameCurve γ β) : T.Avoids β a := fun δ hδ => by
  obtain ⟨ε, hε, rfl⟩ := same
  simp only [Separates, mem_leftOf_conj (preservesOrder_of_mem hε)]
  exact h _ (mul_mem (inv_mem hε) hδ)

theorem pushOffs_swap (a : Chord) : T.pushOffs a.swap = T.pushOffs a := congrArg T.saturate (Set.pair_comm ..)

theorem pushTwists_congr (h : β ∈ T.saturate {T.beside a} ↔ γ ∈ T.saturate {T.beside b}) :
    T.pushTwists a β = T.pushTwists b γ := by
  classical exact if_congr h rfl rfl

variable [hT : T.IsClosed]

theorem SameArc.sameCurve_beside (same : T.SameArc a b) (ha : T.IsArc a) : T.SameCurve (T.beside a) (T.beside b) := by
  obtain ⟨δ, hδ, rfl⟩ := sameArc_iff.1 same
  exact ⟨δ, hδ, (ha.beside_smul (.of_mem hδ)).symm⟩

theorem IsArc.mem_saturate_beside (ha : T.IsArc a) :
    β ∈ T.saturate {T.beside a} ↔ ∃ b, T.SameArc a b ∧ (β = T.beside b ∨ β = (T.beside b)⁻¹) := by
  constructor
  · rintro ⟨_, rfl, ⟨δ, hδ, rfl⟩ | ⟨δ, hδ, rfl⟩⟩ <;>
      exact ⟨_, sameArc_smul hδ a, by simp only [ha.beside_smul (.of_mem hδ)]; simp [mul_assoc]⟩
  · rintro ⟨b, same, rfl | rfl⟩
    exacts [⟨_, rfl, .inl (same.sameCurve_beside ha)⟩, ⟨_, rfl, .inr (same.sameCurve_beside ha).inv⟩]

omit hT in
theorem mem_pushOffs_iff : β ∈ T.pushOffs a ↔ β ∈ T.saturate {T.beside a} ∨ β ∈ T.saturate {T.beside a.swap} := by
  simp [pushOffs, saturate]

theorem IsArc.mem_pushOffs (ha : T.IsArc a) :
    β ∈ T.pushOffs a ↔ ∃ b ∈ T.arcs {a}, β = T.beside b ∨ β = (T.beside b)⁻¹ := by
  rw [mem_pushOffs_iff, ha.mem_saturate_beside, ha.swap.mem_saturate_beside, ← exists_or]
  exact exists_congr fun b => by simp [arcs, or_and_right]

theorem IsArc.beside_mem_pushOffs (ha : T.IsArc a) (hb : b ∈ T.arcs {a}) : T.beside b ∈ T.pushOffs a :=
  ha.mem_pushOffs.2 ⟨b, hb, .inl rfl⟩

theorem IsArc.avoids_of_mem_pushOffs (ha : T.IsArc a) (h : β ∈ T.pushOffs a) : T.Avoids β a := by
  have right {a} (ha : T.IsArc a) (h : β ∈ T.saturate {T.beside a}) : T.Avoids β a := by
    have : T.Avoids (T.beside a) a := fun δ hδ =>
      ha.beside_apply ▸ ha.runsBeside.not_separates ha.isCurve_beside.apply_ne hδ
    obtain ⟨_, rfl, same | same⟩ := h
    exacts [this.congr same, (this.inv ha.isCurve_beside.isHyperbolic).congr same]
  exact (mem_pushOffs_iff.1 h).elim (right ha) fun h δ hδ separates => right ha.swap h δ hδ separates.symm

theorem IsArc.avoids_beside (ha : T.IsArc a) (hb : b ∈ T.arcs {a}) : T.Avoids (T.beside b) a :=
  ha.avoids_of_mem_pushOffs (ha.beside_mem_pushOffs hb)

theorem Avoids.not_crosses (h : T.Avoids γ a) (ha : T.IsArc a) (hγ : IsHyperbolic γ) (hβ : β ∈ T.pushOffs a) :
    ¬ Crosses γ β := fun crosses => by
  obtain ⟨b, hb, eq⟩ := ha.mem_pushOffs.1 hβ
  have arc := ha.of_mem_arcs hb
  have : Crosses γ (T.beside b) := by
    rcases eq with rfl | rfl
    exacts [crosses, crosses_inv_right.1 crosses]
  obtain ⟨k, separates⟩ := this.exists_separates hγ arc.beside_mem b.1
  exact (arc.beside_apply ▸ separates) (h.iff (ha.lifted.apply_mem (zpow_mem arc.beside_mem k) hb))

/-- The two curves beside an arc are disjoint. -/
theorem IsArc.isCurveSystem_pushOffs (ha : T.IsArc a) : T.IsCurveSystem (T.pushOffs a) := by
  have curve : ∀ γ ∈ ({T.beside a, T.beside a.swap} : Set _), T.IsCurve γ := by
    rintro _ (rfl | rfl)
    exacts [ha.isCurve_beside, ha.swap.isCurve_beside]
  exact isCurveSystem_saturate curve fun γ hγ β hβ δ hδ =>
    (ha.avoids_of_mem_pushOffs (subset_saturate hγ)).not_crosses ha (curve γ hγ).isHyperbolic ⟨β, hβ, .inl ⟨δ, hδ, rfl⟩⟩

/-- A curve misses an arc exactly if it misses the two curves beside it. -/
theorem IsArc.avoids_iff (ha : T.IsArc a) (hγ : T.IsCurve γ) : T.Avoids γ a ↔ ∀ β ∈ T.pushOffs a, ¬ Crosses β γ := by
  refine ⟨fun h β hβ crosses => h.not_crosses ha hγ.isHyperbolic hβ crosses.symm, fun h => ?_⟩
  refine avoids_iff_forall_mem_arcs.2 fun b hb => by_contra fun separates => ?_
  have arc := ha.of_mem_arcs hb
  have hR := ha.isCurveSystem_pushOffs
  obtain ⟨γ', same, crosses⟩ := hγ.exists_crosses_of_separates (x := b.1) arc.beside_mem (arc.beside_apply ▸ separates)
  obtain ⟨δ, hδ, rfl⟩ := same.symm
  have apart {β} (hβ : β ∈ T.pushOffs a) : ¬ Crosses γ' β := fun crosses =>
    h _ (hR.conj_mem β hβ δ hδ) ((crosses_conj (preservesOrder_of_mem hδ)).2 crosses.symm)
  have other : (T.beside b.swap)⁻¹ ∈ _ := hR.inv_mem _ (ha.beside_mem_pushOffs (swap_mem_arcs hb))
  exact crosses.elim (apart (ha.beside_mem_pushOffs hb)) (apart (by simpa [arc.beside_swap] using other))

/-- Every curve runs beside a simple arc. -/
theorem IsCurve.exists_beside (hγ : T.IsCurve γ) : ∃ a, T.IsArc a ∧ (T.beside a = γ ∨ T.beside a = γ⁻¹) := by
  obtain ⟨β, ⟨_, rfl, same | same⟩, runs⟩ := hγ.exists_runsBeside ⊤ <;> obtain ⟨δ, hδ, eq⟩ := same.symm <;>
    have moved := runs.conj (.of_mem hδ)
  exacts [⟨_, moved.isArc, .inl (moved.beside_eq.trans eq)⟩, ⟨_, moved.isArc, .inr (moved.beside_eq.trans eq)⟩]

/-! ## The surface is not a torus -/

/-- If the region on the left of `a` is a strip between two chains, at most two arcs of a system begin on that side. -/
private theorem card_le_two_of_strip {E : Set Chord} (hE : T.IsLiftedSystem E) (ha : a ∈ E)
    (strip : T.SameCurve (T.beside a) (T.beside a.swap)⁻¹) {s : Finset T.Circle} (mem : ∀ y ∈ s, y.chord ∈ E)
    (side : ∀ y ∈ s, y ∈ (T.point a).side) : s.card ≤ 2 := by
  have arc := hE.isArcSystem.isArc ha
  obtain ⟨δ, hδ, eq⟩ := strip
  have runs := eq ▸ arc.runsBeside.conj (.of_mem hδ)
  have link : (δ a.1, (T.beside a.swap)⁻¹ (δ a.1)) ∈ E := by simpa [← eq, arc.beside_apply] using hE.apply_mem hδ ha
  have hβ := arc.swap.isCurve_beside.isHyperbolic
  have hγ := hβ.inv
  have right : a.1 ∉ leftOf (T.beside a.swap)⁻¹ := fun h => hβ.mem_leftOf_inv.1 h arc.runsBeside_swap.mem_leftOf
  have across {z} (hz : T.IsArc (a.1, z)) (h : T.InSector a z) := hβ.mem_leftOf_inv.2 (h.notMem_leftOf arc hz)
  generalize (T.beside a.swap)⁻¹ = γ, δ a.1 = v at runs link hγ right across
  have left (k : ℤ) : (γ ^ k) v ∈ leftOf γ := (runs.zpow_apply k).mem_leftOf
  -- Each of the arcs ends on the opposite chain.
  have ends (y) (hy : y ∈ s) : ∃ k : ℤ, (a.1, (γ ^ k) v) ∈ E ∧ T.point (a.1, (γ ^ k) v) = y := by
    obtain ⟨z, hz, rfl, sector⟩ := arc.exists_inSector (side y hy)
    have mem := hE.mem_of_sameArc hz.sameArc_point.symm (mem _ hy)
    obtain ⟨k, rfl | beyond⟩ := runs.eq_or_beyond hγ (across hz sector)
    · exact ⟨k, mem, rfl⟩
    have unlinked := hE.not_linked mem (hE.apply_mem (zpow_mem runs.mem k) link)
    rw [← Perm.mul_apply _ γ, (Commute.zpow_self γ k).eq, Perm.mul_apply] at unlinked
    exfalso
    by_picture [beyond, hγ.ccw_left (left k) right, unlinked]
  -- If two of these ends were not neighbours, one arc would cross a translate of the other.
  have near {i j : ℤ} (hi : (a.1, (γ ^ i) v) ∈ E) (hj : (a.1, (γ ^ j) v) ∈ E) : ¬ 1 + i < j := fun lt => by
    have unlinked := hE.not_linked hj (hE.apply_mem runs.mem hi)
    rw [← Perm.mul_apply γ, ← zpow_one_add] at unlinked
    by_picture [(hγ.ccw_zpow_left runs.mem_leftOf right).2 lt, hγ.ccw_right (left j) right, unlinked]
  by_contra! three
  obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz⟩ := Finset.two_lt_card.1 three
  obtain ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, k, hk, rfl⟩ := And.intro (ends x hx) (And.intro (ends y hy) (ends z hz))
  obtain rfl | rfl | rfl : i = j ∨ i = k ∨ j = k := by
    have := near hi hj; have := near hj hi; have := near hi hk
    have := near hk hi; have := near hj hk; have := near hk hj
    omega
  exacts [xy rfl, xz rfl, yz rfl]

/-- The two curves are different, since the surface is not a torus. -/
theorem IsArc.beside_swap_notMem (ha : T.IsArc a) : T.beside a.swap ∉ T.saturate {T.beside a} := fun mem => by
  classical
  obtain ⟨b, same, eq | eq⟩ := ha.mem_saturate_beside.1 mem
  · have hb := ha.congr same
    obtain ⟨k, eq⟩ := hb.exists_zpow_smul_eq ha.swap (ha.apart.swap_left.congr (.refl _) same) eq
    exact not_sameArc_swap ha.ne (same.trans (eq ▸ sameArc_smul (zpow_mem hb.beside_mem k) b))
  -- So the regions are strips. Extend the arc to a triangulation, and let `s` be the set of its oriented edges.
  have strip : T.SameCurve (T.beside a) (T.beside a.swap)⁻¹ := by simpa [eq] using same.sameCurve_beside ha
  obtain ⟨T', φ, hφ, edge⟩ := ha.exists_frame
  have hE := hφ.isLiftedSystem
  have edges (e) : φ • T'.liftEdge e ∈ frameEdges φ := by
    simpa [frameEdges, smul_chord] using (T'.over_liftEdge e).farey
  have arcs (e) : T'.IsArc (T'.liftEdge e) := isArc_of_farey (T'.over_liftEdge e).farey
  let s := Finset.univ.image fun e => T.point (φ • T'.liftEdge e)
  have card : s.card = T.size := by
    rw [Finset.card_image_of_injective _ fun e e' eq => ?_, Finset.card_univ, Fintype.card_fin, hφ.size_eq]
    obtain ⟨γ, hγ, h₁, h₂⟩ := (sameArc_smul_iff hφ).1 ((point_eq_point_iff ((arcs e).map hφ) ((arcs e').map hφ)).1 eq)
    exact (h₁ ▸ h₂ ▸ (T'.over_liftEdge e).map hγ).unique (T'.over_liftEdge e')
  have mem (y) (hy : y ∈ s) : y.chord ∈ frameEdges φ := by
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hy
    exact hE.mem_of_sameArc ((arcs e).map hφ).sameArc_point (edges e)
  -- At most two of them lie on each side of the arc, which makes six in all.
  have half {a} (edge : a ∈ frameEdges φ) (strip : T.SameCurve (T.beside a) (T.beside a.swap)⁻¹) :
      (insert (T.point a) (s.filter (· ∈ (T.point a).side))).card ≤ 3 :=
    (Finset.card_insert_le ..).trans (Nat.succ_le_succ (card_le_two_of_strip hE edge strip
      (fun y hy => mem y (Finset.mem_filter.1 hy).1) fun y hy => (Finset.mem_filter.1 hy).2))
  have : s.card ≤ 3 + 3 := by
    refine (Finset.card_le_card fun y hy => ?_).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add (half edge strip) (half (a := a.swap) (hE.swap_mem edge) (by simpa using strip.inv.symm))))
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, hy, true_and]
    simp only [ha.point_swap, Circle.side, Circle.rev_rev, Set.mem_ofPred_eq]
    by_picture [(T.point a).rev_ne]
  have genus := hT.two_le_genus
  rw [Triangulation.genus, hT.vertices_eq] at genus
  omega

theorem IsArc.isTwisting_pushTwists (ha : T.IsArc a) : T.IsTwisting (T.pushOffs a) (T.pushTwists a) :=
  have hR := ha.isCurve_beside.isCurveSystem
  ⟨ha.isCurveSystem_pushOffs, fun _ _ => pushTwists_congr hR.inv_mem_iff, fun γ _ _ hδ =>
    pushTwists_congr (hR.preserves hδ γ)⟩

theorem IsArc.pushTwists_beside (ha : T.IsArc a) (same : T.SameArc a b) : T.pushTwists a (T.beside b) = -1 :=
  ite_eq_left (ha.mem_saturate_beside.2 ⟨b, same, .inl rfl⟩)

theorem IsArc.pushTwists_of_mem_swap (ha : T.IsArc a) (h : β ∈ T.saturate {T.beside a.swap}) :
    T.pushTwists a β = 1 := by
  have hR := ha.isCurve_beside.isCurveSystem
  refine ite_eq_right fun mem => ha.beside_swap_notMem ?_
  obtain ⟨_, rfl, same | same⟩ := h
  exacts [hR.mem_of_sameCurve mem same.symm, hR.inv_mem_iff.1 (hR.mem_of_sameCurve mem same.symm)]

theorem IsArc.pushTwists_beside_swap (ha : T.IsArc a) (same : T.SameArc a b) : T.pushTwists a (T.beside b.swap) = 1 :=
  ha.pushTwists_of_mem_swap (ha.swap.mem_saturate_beside.2 ⟨_, same.swap, .inl rfl⟩)

theorem IsArc.pushTwists_swap (ha : T.IsArc a) (h : β ∈ T.pushOffs a) :
    T.pushTwists a.swap β = -1 * T.pushTwists a β := by
  rcases mem_pushOffs_iff.1 h with h | h
  · rw [ha.swap.pushTwists_of_mem_swap h, pushTwists, ite_eq_left h]; rfl
  · rw [ha.pushTwists_of_mem_swap h, pushTwists, ite_eq_left h]; rfl

/-- No axis has a chain on both sides. -/
theorem IsArc.beside_ne_inv (ha : T.IsArc a) (hb : b ∈ T.arcs {a}) (hc : c ∈ T.arcs {a}) :
    T.beside b ≠ (T.beside c)⁻¹ := by
  have arc := ha.of_mem_arcs hc
  have : T.SameArc c b ∨ T.SameArc c.swap b := by
    obtain ⟨⟨_, rfl, h | h⟩, _, rfl, h' | h'⟩ := And.intro hb hc
    exacts [.inl (h'.symm.trans h), .inr (h'.swap.symm.trans h), .inr (h'.swap.symm.trans h), .inl (h'.symm.trans h)]
  intro eq
  rcases this with same | same
  · exact arc.isCurve_beside.not_sameCurve_inv (eq ▸ same.sameCurve_beside arc)
  · exact arc.beside_swap_notMem ⟨_, rfl, .inr (eq ▸ (same.sameCurve_beside arc.swap).symm)⟩

/-! ## The curves along the boundary of a region -/

/-- Every cusp lies beyond one of them. -/
theorem IsArc.exists_mem_leftOf_beside (ha : T.IsArc a) (z : Cusp) :
    ∃ c ∈ T.arcs {a}, SameRegion (T.arcs {a}) a c ∧ z ∈ leftOf (T.beside c.swap) := by
  obtain ⟨s, hs, -⟩ := ha.exists_sector (ha.isCurve_beside.apply_ne z)
  obtain ⟨c, hc, same, hides⟩ := ha.lifted.exists_side (self_mem_arcs a) hs
  have arc := (ha.of_mem_arcs hc).swap
  exact ⟨c, hc, same, by_contra fun right =>
    hides (arc.beside_apply ▸ arc.isCurve_beside.isHyperbolic.ccw_left arc.runsBeside.mem_leftOf right).rotate⟩

section

variable (ha : T.IsArc a) (hb : b ∈ T.arcs {a}) (hc : c ∈ T.arcs {a}) (same : SameRegion (T.arcs {a}) b c)
include ha hb

private theorem beside_swap_eq_of_forall (he : e ∈ T.arcs {a}) (left : b.1 ∈ leftOf (T.beside e))
    (right : ∀ k : ℤ, ¬ OnLeft (T.beside e ^ k • e) b) : T.beside b.swap = T.beside e := by
  have arc := ha.of_mem_arcs he
  have := arc.runsBeside.exists_swap_eq arc.isCurve_beside.isHyperbolic (ha.of_mem_arcs hb) left
    (((ha.avoids_beside he).iff hb).1 left)
  rw [arc.beside_apply] at this
  obtain ⟨k, eq⟩ := this right
  exact eq ▸ arc.beside_zpow_smul k

include hc same

/-- The only sides of a region that lie beyond the curve of one of its chains are the links of that chain. -/
theorem IsArc.beside_swap_eq (left : c.1 ∈ leftOf (T.beside b.swap)) : T.beside c.swap = T.beside b.swap :=
  beside_swap_eq_of_forall ha hc (swap_mem_arcs hb) left fun k on =>
    have keeps := zpow_mem (ha.beside_swap_mem_regionGroup hb) k
    have mem := ha.lifted.apply_mem keeps.1 hb
    (onLeft_swap (e := T.beside b.swap ^ k • b) (ha.lifted.ne mem) (ha.lifted.ne hc)).1 on
      ((keeps.2.symm.trans same _ mem).1 (onLeft_self _))

/-- No other curve passes between two sides of a region. -/
theorem IsArc.beside_swap_eq_of_separates (he : e ∈ T.arcs {a}) (left : b.1 ∈ leftOf (T.beside e))
    (right : c.1 ∉ leftOf (T.beside e)) : T.beside b.swap = T.beside e := by
  refine beside_swap_eq_of_forall ha hb he left fun k on => ?_
  have mem : T.beside e ^ k • e ∈ _ := ha.lifted.apply_mem (zpow_mem (ha.of_mem_arcs he).beside_mem k) he
  have arc := ha.of_mem_arcs mem
  have ccw := arc.isCurve_beside.isHyperbolic.ccw_left arc.runsBeside.mem_leftOf
    (((ha.of_mem_arcs he).beside_zpow_smul k).symm ▸ right)
  rw [arc.beside_apply] at ccw
  by_picture [ccw, (same _ mem).1 on, ha.lifted.ne hc]

/-- The curves of two different chains of a region cut off disjoint intervals. -/
theorem IsArc.beside_swap_eq_of_mem_leftOf {z : Cusp} (h₁ : z ∈ leftOf (T.beside b.swap))
    (h₂ : z ∈ leftOf (T.beside c.swap)) : T.beside b.swap = T.beside c.swap := by
  by_contra ne
  have arc := (ha.of_mem_arcs hb).swap
  have hγ := (ha.of_mem_arcs hc).swap.isCurve_beside.isHyperbolic
  have hβ := arc.isCurve_beside.isHyperbolic
  have runs := (ha.of_mem_arcs hb).runsBeside_swap
  have outside (k : ℤ) : (T.beside b.swap ^ k) b.1 ∉ leftOf (T.beside c.swap) := fun left =>
    have keeps := zpow_mem (ha.beside_swap_mem_regionGroup hb) k
    ne ((arc.beside_zpow_smul k).symm.trans
      (ha.beside_swap_eq hc (ha.lifted.apply_mem keeps.1 hb) (same.symm.trans keeps.2) left))
  obtain ⟨k, rfl | beyond⟩ := runs.eq_or_beyond hβ h₁
  · exact outside k h₂
  have next := outside (1 + k)
  rw [zpow_one_add, Perm.mul_apply] at next
  by_picture [beyond,
    hβ.ccw_left (runs.zpow_apply k).mem_leftOf fun left => ne (ha.beside_swap_eq hb hc same left).symm,
    hγ.not_linked h₂ (ha.of_mem_arcs hc).runsBeside_swap.mem_leftOf (outside k) next]

/-- So one step along a chain carries the interval of any other chain off itself. -/
theorem IsArc.apply_notMem_leftOf_beside (ne : T.beside b.swap ≠ T.beside c.swap) {z : Cusp}
    (left : z ∈ leftOf (T.beside c.swap)) : T.beside b.swap z ∉ leftOf (T.beside c.swap) := fun stays => by
  have arc := (ha.of_mem_arcs hc).swap
  have hβ := (ha.of_mem_arcs hb).swap.isCurve_beside
  have keeps := ha.beside_swap_mem_regionGroup hb
  have curve : T.beside (T.beside b.swap • c).swap = _ := arc.beside_smul (.of_mem keeps.1)
  have eq := ha.beside_swap_eq_of_mem_leftOf (c := T.beside b.swap • c) hc (ha.lifted.apply_mem keeps.1 hc)
    ((same.symm.trans keeps.2).trans (ha.lifted.sameRegion_smul same keeps.1)) stays
    (by rwa [curve, apply_mem_leftOf_conj hβ.isHyperbolic.preservesOrder])
  obtain ⟨k, power⟩ := arc.isCurve_beside.exists_zpow_of_conj_eq keeps.1 (eq.trans curve).symm
  exact (hβ.eq_of_zpow_eq arc.isCurve_beside one_ne_zero ((zpow_one _).trans power)).elim (ne ·.1)
    (ha.beside_ne_inv (swap_mem_arcs hb) (swap_mem_arcs hc) ·.1)

theorem IsArc.leftOf_beside_ssubset (ne : T.beside b.swap ≠ T.beside c.swap) :
    leftOf (T.beside c.swap) ⊂ leftOf (T.beside b.swap)⁻¹ :=
  have hβ := (ha.of_mem_arcs hb).swap.isCurve_beside
  have sub : leftOf (T.beside c.swap) ⊆ leftOf (T.beside b.swap)⁻¹ := fun _ h =>
    hβ.isHyperbolic.mem_leftOf_inv.2 fun h' => ne (ha.beside_swap_eq_of_mem_leftOf hb hc same h' h)
  ⟨sub, fun sup => ha.beside_ne_inv (swap_mem_arcs hc) (swap_mem_arcs hb)
    ((ha.of_mem_arcs hc).swap.isCurve_beside.eq_of_leftOf_eq hβ.inv (Set.Subset.antisymm sub sup))⟩

/-- The axes between two sides of a region. -/
theorem IsArc.eq_or_eq_of_between (hβ : β ∈ T.pushOffs a) (right : b.1 ∉ leftOf β) (left : c.1 ∈ leftOf β) :
    β = (T.beside b.swap)⁻¹ ∨ β = T.beside c.swap := by
  obtain ⟨e, he, rfl | rfl⟩ := ha.mem_pushOffs.1 hβ
  · exact .inr (ha.beside_swap_eq_of_separates hc hb same.symm he left right).symm
  · rw [(ha.of_mem_arcs he).isCurve_beside.isHyperbolic.mem_leftOf_inv] at left right
    exact .inl (by rw [ha.beside_swap_eq_of_separates hb hc same he (not_not.1 right) left])

/-- So a multitwist shifts one side against the other by twisting about the curves of their chains. -/
theorem IsArc.twistShift_eq {d : Perm Cusp → ℤ} (hd : T.IsTwisting (T.pushOffs a) d) :
    twistShift (T.pushOffs a) d b.1 c.1 =
        (T.beside b.swap ^ d (T.beside b.swap))⁻¹ * T.beside c.swap ^ d (T.beside c.swap) := by
  have hβ := (ha.of_mem_arcs hb).swap.isCurve_beside
  have b_left := (ha.of_mem_arcs hb).runsBeside_swap.mem_leftOf
  have c_left := (ha.of_mem_arcs hc).runsBeside_swap.mem_leftOf
  have mem := ha.beside_mem_pushOffs (swap_mem_arcs hb)
  by_cases eq : T.beside b.swap = T.beside c.swap
  · have : AxesCrossed (T.pushOffs a) b.1 c.1 [] := by
      refine ⟨fun β => ⟨nofun, fun ⟨hβ', right, left⟩ => ?_⟩, .nil⟩
      obtain rfl | rfl := ha.eq_or_eq_of_between hb hc same hβ' right left
      exacts [absurd (eq ▸ c_left) (hβ.isHyperbolic.mem_leftOf_inv.1 left), absurd (eq ▸ b_left) right]
    simp [twistShift, this.eq, eq]
  have sub := ha.leftOf_beside_ssubset hb hc same eq
  have b_right : b.1 ∉ leftOf (T.beside b.swap)⁻¹ := fun h => hβ.isHyperbolic.mem_leftOf_inv.1 h b_left
  have : AxesCrossed (T.pushOffs a) b.1 c.1 [(T.beside b.swap)⁻¹, T.beside c.swap] := by
    refine ⟨fun β => ?_, List.pairwise_pair.2 sub⟩
    rw [List.mem_cons, List.mem_singleton]
    refine ⟨?_, fun ⟨h, right, left⟩ => ha.eq_or_eq_of_between hb hc same h right left⟩
    rintro (rfl | rfl)
    · exact ⟨hd.isCurveSystem.inv_mem _ mem, b_right, sub.1 c_left⟩
    · exact ⟨ha.beside_mem_pushOffs (swap_mem_arcs hc), fun h => b_right (sub.1 h), c_left⟩
  simp [twistShift, this.eq, hd.inv _ mem]

end

end Triangulation

end MappingClasses
