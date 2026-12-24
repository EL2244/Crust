import MappingClasses.Closed.Pushing.Facing

/-!
# A region of an arc stays embedded on the closed surface

We claim that different chains of a region lie on walls that face each other, and that these walls lie around the circle
of the closed surface in the same order as the chains lie around the circle of cusps. To prove it we extend the arc to a
triangulation. By `Facing` the claim holds for the corners of each triangle, and it spreads from there along the tree of
triangles.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

/-- `b` is a side of the region on the left of `a`, and has that region on its left too. -/
structure Bounds (T : Triangulation) (a b : Chord) : Prop where
  mem : b ∈ T.arcs {a}
  same : SameRegion (T.arcs {a}) a b

open Pushing

variable {T T' : Triangulation} {a b c d : Chord} {γ φ : Perm Cusp} {p : Cusp}

theorem arcs_singleton_eq (hb : b ∈ T.arcs {a}) : T.arcs {b} = T.arcs {a} := by
  have congr {a b c : Chord} (h : T.SameArc a b) : T.SameArc b c ↔ T.SameArc a c := ⟨h.trans, h.symm.trans⟩
  ext c
  obtain ⟨_, rfl, same | same⟩ := hb <;> simp [arcs, congr same, congr same.swap, or_comm]

namespace Bounds

theorem refl (a : Chord) : T.Bounds a a := ⟨self_mem_arcs a, .refl a⟩

theorem symm (h : T.Bounds a b) : T.Bounds b a := by
  constructor <;> rw [arcs_singleton_eq h.mem]
  exacts [self_mem_arcs a, h.same.symm]

theorem trans (h : T.Bounds a b) (h' : T.Bounds b c) : T.Bounds a c :=
  ⟨arcs_singleton_eq h.mem ▸ h'.mem, h.same.trans (arcs_singleton_eq h.mem ▸ h'.same)⟩

theorem isArc (h : T.Bounds a b) (ha : T.IsArc a) : T.IsArc b := ha.of_mem_arcs h.mem

theorem smul (h : T.Bounds a b) (ha : T.IsArc a) (hγ : γ ∈ T.deck) : T.Bounds (γ • a) (γ • b) := by
  constructor <;> rw [arcs_singleton_eq ((sameArc_smul hγ a).mem_arcs (self_mem_arcs a))]
  exacts [(sameArc_smul hγ b).mem_arcs h.mem, ha.lifted.sameRegion_smul h.same hγ]

theorem not_ccw (h : T.Bounds a b) : ¬ Ccw a.1 b.1 a.2 := by by_picture [(h.same a (self_mem_arcs a)).1 (onLeft_self a)]

end Bounds

variable [T.IsClosed]

theorem IsArc.bounds_zpow_smul (ha : T.IsArc a) (k : ℤ) : T.Bounds a (T.beside a.swap ^ k • a) :=
  have keeps := zpow_mem (ha.beside_swap_mem_regionGroup (self_mem_arcs a)) k
  ⟨(sameArc_smul keeps.1 a).mem_arcs (self_mem_arcs a), keeps.2⟩

theorem IsArc.push_wall_eq_beside (ha : T.IsArc a) : (T.wall a).push = T.push (T.beside a) :=
  ha.push_wall ha.beside_mem ha.beside_apply

/-- The links of a chain lie on one wall. -/
theorem IsArc.wall_eq_of_beside_eq (ha : T.IsArc a) (hb : T.IsArc b) (eq : T.beside a.swap = T.beside b.swap) :
    T.wall a = T.wall b := by
  have : T.wall a.swap = T.wall b.swap :=
    Circle.push_injective (by rw [ha.swap.push_wall_eq_beside, hb.swap.push_wall_eq_beside, eq])
  simpa [ha.wall_swap, hb.wall_swap] using congrArg Circle.rev this

/-- A cusp that lies beyond no side of a region is one of its corners. -/
private theorem exists_bounds (ha : T.IsArc a) (visible : ∀ c, T.Bounds a c → ¬ Ccw c.1 p c.2) :
    ∃ s, T.Bounds a (p, s) := by
  obtain ⟨q, edge⟩ := exists_farey p
  obtain ⟨s, hs, -⟩ := ha.exists_sector edge.ne.symm
  obtain ⟨c, mem, same, hides⟩ := ha.lifted.exists_side (self_mem_arcs a) hs
  have hc := ha.of_mem_arcs mem
  obtain rfl | rfl : p = c.1 ∨ p = c.2 := by by_picture [hc.ne, hides, visible c ⟨mem, same⟩]
  · exact ⟨_, mem, same⟩
  · have next := Bounds.trans ⟨mem, same⟩ (hc.bounds_zpow_smul (-1))
    exact ⟨_, by simpa only [zpow_neg_one, smul_chord, hc.inv_beside_swap_apply] using next⟩

/-! ## Three chains in order -/

variable (T) in
/-- The chain of a side, given by its curve, together with its wall. -/
private def chain (b : Chord) : Perm Cusp × T.Circle := (T.beside b.swap, T.wall b)

/-- Two chains are equal, or their walls face each other. -/
private def EqOrFacing (u v : Perm Cusp × T.Circle) : Prop := u = v ∨ u.2.Facing v.2

/-- Any two of the three chains are equal or face each other, and their walls do not lie clockwise. -/
private structure InOrder (u v w : Perm Cusp × T.Circle) : Prop where
  first : EqOrFacing u v
  second : EqOrFacing v w
  third : EqOrFacing w u
  not_ccw : ¬ Ccw u.2 w.2 v.2

omit [T.IsClosed] in
private theorem EqOrFacing.symm {u v : Perm Cusp × T.Circle} (h : EqOrFacing u v) : EqOrFacing v u :=
  Or.imp .symm .symm h

omit [T.IsClosed] in
private theorem InOrder.rotate {u v w : Perm Cusp × T.Circle} (h : InOrder u v w) : InOrder v w u :=
  ⟨h.second, h.third, h.first, fun ccw => h.not_ccw ccw.rotate⟩

omit [T.IsClosed] in
/-- The claim survives when we change the diagonal of a quadrilateral. -/
private theorem InOrder.flip {u v w t : Perm Cusp × T.Circle} (h : InOrder u v w) (h' : InOrder u w t)
    (diagonal : u.2.Facing w.2) :
    InOrder u v t := by
  refine ⟨h.first, ?_, h'.third, by by_picture [diagonal.1.ne₁₃, h.not_ccw, h'.not_ccw]⟩
  obtain rfl | uv := h.first
  · exact h'.third.symm
  obtain rfl | vw := h.second
  · exact h'.second
  obtain rfl | wt := h'.second
  · exact h.second
  obtain rfl | tu := h'.third
  · exact h.first.symm
  exact .inr (by by_picture [diagonal, uv, vw, h.not_ccw, wt, tu, h'.not_ccw])

section

variable (hφ : IsLift T' T φ) (edge : a ∈ frameEdges φ)
include hφ edge

/-- An edge between two corners of the region is a side, or else runs through the region. -/
private theorem spans_or (hb : T.Bounds a b) (hc : T.Bounds a c) (joined : (b.1, c.1) ∈ frameEdges φ) :
    Spans T (frameEdges φ) b c ∨ T.chain b = T.chain c ∧ (T.Bounds a (b.1, c.1) ∨ T.Bounds a (c.1, b.1)) := by
  have hE := hφ.isLiftedSystem
  have ha := hE.isArcSystem.isArc edge
  have sub := hE.arcs_subset (Set.singleton_subset_iff.2 edge)
  have half {b c} (hb : T.Bounds a b) (hc : T.Bounds a c) (ne : b.1 ≠ c.1) :
      T.InSector b c.1 ∨ T.chain b = T.chain c ∧ (T.Bounds a (b.1, c.1) ∨ T.Bounds a (c.1, b.1)) := by
    have arc := hb.isArc ha
    have before : T.Bounds a (T.previous b, b.1) := by
      simpa only [zpow_one, arc.beside_swap_smul] using hb.trans (arc.bounds_zpow_smul 1)
    have same (left : c.1 ∈ leftOf (T.beside b.swap)) : T.chain b = T.chain c :=
      have eq := (ha.beside_swap_eq hb.mem hc.mem (hb.same.symm.trans hc.same) left).symm
      Prod.ext eq (arc.wall_eq_of_beside_eq (hc.isArc ha) eq)
    have left : ¬ Ccw (T.previous b) c.1 b.1 := (before.symm.trans hc).not_ccw
    obtain sector | eq | eq : T.InSector b c.1 ∨ c.1 = b.2 ∨ c.1 = T.previous b := by
      by_picture [arc.ccw_previous, ne, (hb.symm.trans hc).not_ccw, left]
    · exact .inl sector
    · exact .inr ⟨same (eq ▸ arc.swap.runsBeside.mem_leftOf), .inl (eq ▸ hb)⟩
    · exact .inr ⟨same (eq ▸ arc.swap.isCurve_beside.isHyperbolic.apply_mem_leftOf.2 arc.runsBeside_swap.mem_leftOf),
        .inr (eq ▸ before)⟩
  refine (half hb hc (hE.ne joined)).elim (fun sector => ?_) .inr
  exact (half hc hb (hE.ne joined).symm).imp (fun sector' => ⟨hE, sub hb.mem, sub hc.mem, joined, sector, sector',
    ((hb.isArc ha).mem_arcs_iff_point (hc.isArc ha)).1 (hb.symm.trans hc).mem⟩) fun h => ⟨h.1.symm, h.2.symm⟩

private theorem facing_of_between {e : Chord} (hb : T.Bounds a b) (hc : T.Bounds a c) (hd : T.Bounds a d)
    (he : T.Bounds a e)
    (joined : (b.1, c.1) ∈ frameEdges φ) (right : Ccw b.1 d.1 c.1) (left : Ccw b.1 c.1 e.1) :
    (T.wall b).Facing (T.wall c) :=
  ((spans_or hφ edge hb hc joined).resolve_right fun side =>
    side.2.elim (fun h => (h.symm.trans hd).not_ccw right) fun h => (h.symm.trans he).not_ccw left.rotate).facing

/-- The claim for the corners of a triangle. -/
private theorem inOrder_triangle (hb : T.Bounds a b) (hc : T.Bounds a c) (hd : T.Bounds a d)
    (t : IsTriangle T (frameEdges φ) b.1 c.1 d.1) : InOrder (T.chain b) (T.chain c) (T.chain d) := by
  have h₁ := (spans_or hφ edge hb hc t.mem₁).symm
  have h₂ := (spans_or hφ edge hc hd t.mem₂).symm
  have h₃ := (spans_or hφ edge hd hb t.mem₃).symm
  exact ⟨h₁.imp (·.1) (·.facing), h₂.imp (·.1) (·.facing), h₃.imp (·.1) (·.facing), fun ccw => ccw.asymm <|
    (h₁.resolve_left fun h => ccw.ne₁₃ (by rw [h.1])).ccw_wall (h₂.resolve_left fun h => ccw.ne₂₃ (by rw [h.1]))
      (h₃.resolve_left fun h => ccw.ne₁₂ (by rw [h.1])) t.ccw⟩

/-- The claim for two ends of an edge and any third corner. -/
private theorem inOrder_beyond (hd : T.Bounds a d) {x y : Cusp} (farey : Farey x y) (ccw : Ccw (φ x) (φ y) d.1) :
    ∀ s t, T.Bounds a (φ x, s) → T.Bounds a (φ y, t) → InOrder (T.chain (φ x, s)) (T.chain (φ y, t)) (T.chain d) := by
  have hE := hφ.isLiftedSystem
  obtain ⟨p, q⟩ := d
  obtain ⟨p, rfl⟩ := φ.surjective p
  have left {c z s} (hc : T.Bounds a c) (hz : T.Bounds a (z, s)) : ¬ Ccw c.1 z c.2 := (hc.symm.trans hz).not_ccw
  -- The apex of the next triangle is a corner too.
  have apex {x y z s t} (h : FareyTriangle x y z) (ccw : Ccw x y p) (hx : T.Bounds a (φ x, s))
      (hy : T.Bounds a (φ y, t)) : ∃ u, T.Bounds a (φ z, u) := by
    refine exists_bounds (hE.isArcSystem.isArc edge) fun c hc => ?_
    have mem := hE.arcs_subset (Set.singleton_subset_iff.2 edge) hc.mem
    have tri := h.isTriangle hφ
    intro hidden
    obtain ⟨h₁, h₂⟩ : c.1 = φ y ∧ c.2 = φ x := by
      by_picture [hidden, tri.ccw, left hc hx, left hc hy, hE.not_linked mem tri.mem₂, hE.not_linked mem tri.mem₃]
    exact left hc hd (h₁ ▸ h₂ ▸ (hφ.ccw ccw).rotate)
  refine Farey.induction_towards (P := fun x y => ∀ s t, T.Bounds a (φ x, s) → T.Bounds a (φ y, t) →
    InOrder (T.chain (φ x, s)) (T.chain (φ y, t)) (T.chain (φ p, q))) ?_ ?_ ?_ farey (hφ.ccw_iff.1 ccw)
  · exact fun x y h s t hx hy => inOrder_triangle hφ edge hx hy hd (h.isTriangle hφ)
  · intro x y z h ccw ih s t hx hy
    obtain ⟨u, hz⟩ := apex h (h.ccw.trans ccw) hx hy
    exact (inOrder_triangle hφ edge hx hy hz (h.isTriangle hφ)).flip (ih s u hx hz)
      (facing_of_between hφ edge hx hz hy hd (hE.swap_mem (h.isTriangle hφ).mem₃) (hφ.ccw h.ccw) (hφ.ccw ccw))
  · intro x y z h ccw ih s t hx hy
    obtain ⟨u, hz⟩ := apex h (by by_picture [h.ccw, ccw]) hx hy
    exact ((ih u t hz hy).rotate.flip (inOrder_triangle hφ edge hx hy hz (h.isTriangle hφ)).rotate
      (facing_of_between hφ edge hy hz hd hx (h.isTriangle hφ).mem₂ (hφ.ccw ccw.rotate)
        (hφ.ccw h.ccw.rotate))).rotate.rotate

end

/-- Two sides of a region belong to one chain, or else their walls face each other. -/
theorem Bounds.beside_eq_or_facing (hb : T.Bounds a b) (ha : T.IsArc a) :
    T.beside b.swap = T.beside a.swap ∨ (T.wall a).Facing (T.wall b) := by
  by_cases left : b.1 ∈ leftOf (T.beside a.swap)
  · exact .inl (ha.beside_swap_eq (self_mem_arcs a) hb.mem hb.same left)
  obtain ⟨T', φ, hφ, edge⟩ := ha.exists_frame
  have ccw : Ccw a.1 a.2 b.1 :=
    (ha.swap.beside_apply ▸ ha.swap.isCurve_beside.isHyperbolic.ccw_left ha.swap.runsBeside.mem_leftOf left).rotate
  have next := ha.bounds_zpow_smul (-1)
  rw [zpow_neg_one, smul_chord, ha.inv_beside_swap_apply] at next
  have := (inOrder_beyond hφ edge hb edge (by simpa) a.2 _ (by simpa using Bounds.refl a) (by simpa using next)).third
  rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at this
  exact Or.imp (congrArg Prod.fst) .symm this

/-- The walls of the sides of a region lie in the same cyclic order as the sides. -/
theorem Bounds.not_ccw_wall (hb : T.Bounds a b) (hc : T.Bounds a c) (ha : T.IsArc a) (ccw : Ccw a.1 b.1 c.1) :
    ¬ Ccw (T.wall a) (T.wall c) (T.wall b) := by
  obtain ⟨T', φ, hφ, edge⟩ := ha.exists_frame
  have hE := hφ.isLiftedSystem
  let Behind (x y : Cusp) (b : Chord) := b.1 = φ x ∨ Ccw (φ x) b.1 (φ y)
  have behind {x y} {b : Chord} (h : φ⁻¹ b.1 = x ∨ Ccw x (φ⁻¹ b.1) y) : Behind x y b :=
    h.imp Perm.inv_eq_iff_eq.1 fun h => by simpa using hφ.ccw h
  obtain ⟨x, y, z, h, pa, pb, pc⟩ := exists_median (hφ.inv.ccw ccw)
  -- The triangle amid the three corners lies in the region.
  have corner {x y z b d} (h : FareyTriangle x y z) (hb : T.Bounds a b) (hd : T.Bounds a d) (pb : Behind x y b)
      (pd : Behind z x d) : ∃ s, T.Bounds a (φ x, s) := by
    refine exists_bounds ha fun c hc hidden => ?_
    have mem := hE.arcs_subset (Set.singleton_subset_iff.2 edge) hc.mem
    have tri := h.isTriangle hφ
    by_picture [tri.ccw, hidden, hE.not_linked mem tri.mem₁, hE.not_linked mem tri.mem₃, pb, (hc.symm.trans hb).not_ccw,
      pd, (hc.symm.trans hd).not_ccw]
  obtain ⟨s, hx⟩ := corner h (.refl a) hc (behind pa) (behind pc)
  obtain ⟨t, hy⟩ := corner h.rotate hb (.refl a) (behind pb) (behind pa)
  obtain ⟨u, hz⟩ := corner h.rotate.rotate hc hb (behind pc) (behind pb)
  -- The wall of each given corner lies between those of two corners of that triangle.
  have between {x y z s t u b} (h : FareyTriangle x y z) (hx : T.Bounds a (φ x, s)) (hy : T.Bounds a (φ y, t))
      (hz : T.Bounds a (φ z, u)) (hb : T.Bounds a b) (pb : Behind x y b) :
      T.wall b = T.wall (φ x, s) ∨ T.wall b = T.wall (φ y, t) ∨ Ccw (T.wall (φ x, s)) (T.wall b) (T.wall (φ y, t)) := by
    rcases pb with eq | beyond
    · exact .inl ((hb.isArc ha).wall_eq_of_beside_eq (hx.isArc ha)
        (ha.beside_swap_eq hx.mem hb.mem (hx.same.symm.trans hb.same) (eq ▸ (hx.isArc ha).runsBeside_swap.mem_leftOf)))
    have order : ¬ Ccw (T.wall _) (T.wall b) (T.wall _) :=
      (inOrder_beyond hφ edge hb h.farey.symm beyond.rotate.rotate t s hy hx).not_ccw
    by_picture [(facing_of_between hφ edge hx hy hb hz (h.isTriangle hφ).mem₁ beyond (hφ.ccw h.ccw)).1.ne₁₃, order]
  have triangle : ¬ Ccw (T.wall _) (T.wall _) (T.wall _) :=
    (inOrder_triangle hφ edge hx hy hz (h.isTriangle hφ)).not_ccw
  by_picture [triangle, between h hx hy hz (.refl a) (behind pa), between h.rotate hy hz hx hb (behind pb),
    between h.rotate.rotate hz hx hy hc (behind pc)]

end Triangulation

end MappingClasses
