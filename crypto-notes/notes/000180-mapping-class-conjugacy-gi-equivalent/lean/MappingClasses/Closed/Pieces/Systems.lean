import MappingClasses.Closed.Pushing.Curves
import MappingClasses.Pieces.Defs

/-!
# Curve systems of a closed surface

A *wall* is an oriented lift of a curve to the universal cover of the closed surface. It is named by the point of
`T.Circle` at which it ends (see `Closed/Pushing/Defs`). So a curve system of the closed surface is a set of walls.

Once the puncture has been put on one of its curves, that curve is an arc, and the system has a *preferred preimage* in
the punctured surface: all the curves that lie over it and miss the arc. By (8.1) this is a curve system, with two
copies of the chosen curve and one of every other. It is the `R_γ` of the proof of Lemma 8.5(d). Since it has few
curves, the curves of an invariant system have short orbits.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable {T T' : Triangulation} {β γ δ φ f : Perm Cusp} {a a' : Chord} {R : Set (Perm Cusp)} {g p : Perm T.Circle}
  {x y z : T.Circle} {W : Set T.Circle} {W' : Set T'.Circle}

/-- The two walls cover the same oriented curve of the closed surface. -/
def Circle.SameCurve (x y : T.Circle) : Prop := ∃ p ∈ T.pi, y = p x

/-- `W` consists of all walls, in both directions, over a set of disjoint curves of the closed surface. -/
structure IsWallSystem (T : Triangulation) (W : Set T.Circle) : Prop where
  rev_mem : ∀ x ∈ W, x.rev ∈ W
  apply_mem : ∀ x ∈ W, ∀ p ∈ T.pi, p x ∈ W
  not_transverse : ∀ x ∈ W, ∀ y ∈ W, ¬ x.Transverse y

/-- The preferred preimage: the curves of the punctured surface that miss the arc `a` and lie over `W`. -/
def curvesOver (T : Triangulation) (W : Set T.Circle) (a : Chord) : Set (Perm Cusp) :=
  {γ | T.IsCurve γ ∧ T.Avoids γ a ∧ T.axis γ ∈ W}

theorem Avoids.conj_of_sameArc (h : T.Avoids γ a) (hφ : IsLift T T' φ) (same : T'.SameArc (φ • a) a') :
    T'.Avoids (φ * γ * φ⁻¹) a' := fun δ hδ sep => by
  obtain ⟨ε, hε, e₁, e₂⟩ := same
  refine h _ (hφ.inv_conj_mem (mul_mem hδ hε)) ((separates_conj hφ.preservesOrder).1 ?_)
  simpa [← e₁, ← e₂, smul_chord] using sep

namespace Circle.SameCurve

theorem refl (x : T.Circle) : x.SameCurve x := ⟨1, one_mem _, rfl⟩

theorem symm (h : x.SameCurve y) : y.SameCurve x := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨p⁻¹, inv_mem hp, by simp⟩

theorem trans (h : x.SameCurve y) (h' : y.SameCurve z) : x.SameCurve z := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨q, hq, rfl⟩ := h'
  exact ⟨q * p, mul_mem hq hp, rfl⟩

theorem mem_walls (h : x.SameCurve y) : y ∈ x.walls := h.imp fun _ k => ⟨k.1, .inl k.2⟩

variable [T.IsClosed]

theorem rev (h : x.SameCurve y) : x.rev.SameCurve y.rev := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨p, hp, Circle.rev_apply (pi_le_mod hp) x⟩

theorem apply (h : x.SameCurve y) (hg : g ∈ T.mod) : (g x).SameCurve (g y) := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨_, conj_mem_pi hg hp, by simp⟩

theorem pow (h : x.SameCurve (g x)) (hg : g ∈ T.mod) : ∀ n : ℕ, x.SameCurve ((g ^ n) x)
  | 0 => .refl x
  | n + 1 => pow_succ' g n ▸ h.trans ((h.pow hg n).apply hg)

end Circle.SameCurve

theorem IsWallSystem.mem_of_sameCurve (hW : T.IsWallSystem W) (hx : x ∈ W) (h : x.SameCurve y) : y ∈ W := by
  obtain ⟨p, hp, rfl⟩ := h
  exact hW.apply_mem x hx p hp

theorem IsWallSystem.walls_subset (hW : T.IsWallSystem W) (hx : x ∈ W) : x.walls ⊆ W := by
  rintro _ ⟨p, hp, rfl | rfl⟩
  exacts [hW.apply_mem x hx p hp, hW.apply_mem _ (hW.rev_mem x hx) p hp]

variable [T.IsClosed]

theorem Circle.transverse_apply_apply (hg : g ∈ T.mod) : (g x).Transverse (g y) ↔ x.Transverse y := by
  simp only [Circle.Transverse, Circle.rev_apply hg, (preservesOrder_of_mem_mod hg).linked_iff]

/-- A deck transformation takes one wall to another exactly if it conjugates the pushes along them. -/
theorem Circle.conj_push_eq_iff {b s t : T.pi} (hs : s.1 = x.push) (ht : t.1 = y.push) :
    b * s * b⁻¹ = t ↔ b.1 x = y := by
  rw [← push_injective.eq_iff, push_apply (pi_le_mod b.2), ← hs, ← ht]
  exact Subtype.ext_iff

theorem Circle.isConj_iff_sameCurve {s t : T.pi} (hs : s.1 = x.push) (ht : t.1 = y.push) :
    IsConj s t ↔ x.SameCurve y := by
  simp only [isConj_iff, conj_push_eq_iff hs ht]
  exact ⟨fun ⟨b, eq⟩ => ⟨b, b.2, eq.symm⟩, fun ⟨b, hb, eq⟩ => ⟨⟨b, hb⟩, eq.symm⟩⟩

theorem Circle.isWallSystem_walls (x : T.Circle) : T.IsWallSystem x.walls :=
  ⟨fun _ => rev_mem_walls, fun _ h _ hp => apply_mem_walls hp h,
    fun _ hy _ hz => not_transverse_of_mem_walls (walls_eq hy ▸ hz)⟩

/-- If the wall `y` crosses one wall of a curve, then every wall of that curve is crossed by a translate of `y`. -/
theorem Circle.Transverse.exists_of_mem_walls (h : x.Transverse y) (hz : z ∈ x.walls) :
    ∃ w, y.SameCurve w ∧ z.Transverse w := by
  obtain ⟨p, hp, rfl | rfl⟩ := hz <;> refine ⟨p y, ⟨p, hp, rfl⟩, (transverse_apply_apply (pi_le_mod hp)).2 ?_⟩
  · exact h
  · rw [Circle.Transverse, rev_rev]
    exact Linked.swap_left h

/-! ## Filling in the puncture -/

theorem SameCurve.axis (h : T.SameCurve γ β) (hγ : T.IsCurve γ) : (T.axis γ).SameCurve (T.axis β) := by
  obtain ⟨δ, hδ, rfl⟩ := h
  exact ⟨_, push_mem_pi hδ, hγ.axis_deck_conj hδ⟩

theorem IsCurve.exists_axis_eq (hγ : T.IsCurve γ) (h : (T.axis γ).SameCurve x) :
    ∃ β, T.SameCurve γ β ∧ T.axis β = x := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨δ, hδ, rfl⟩ := mem_pi_iff.1 hp
  exact ⟨_, ⟨δ, hδ, rfl⟩, hγ.axis_deck_conj hδ⟩

theorem IsArc.sameCurve_axis_beside (ha : T.IsArc a) : (T.point a).SameCurve (T.axis (T.beside a)) :=
  ⟨_, push_mem_pi (T.position_mem a.1), ha.axis_beside⟩

/-- Filling in the puncture commutes with all classes. -/
theorem IsCurve.sameCurve_circle_axis (hγ : T.IsCurve γ) (hφ : IsLift T T' φ) :
    (hφ.circle (T.axis γ)).SameCurve (T'.axis (φ * γ * φ⁻¹)) := by
  have := hφ.isClosed
  obtain ⟨a, ha, eq⟩ := hγ.exists_beside
  have key : (hφ.circle (T.axis (T.beside a))).SameCurve (T'.axis (φ * T.beside a * φ⁻¹)) := by
    obtain ⟨p, hp, e⟩ := ha.sameCurve_axis_beside
    obtain ⟨ψ, hψ, -, rfl⟩ := mem_mod_iff.1 (pi_le_mod hp)
    rw [e, hφ.circle_act hψ, hφ.circle_point ha, ← ha.beside_smul hφ]
    exact (Circle.SameCurve.symm ⟨_, hφ.act_conj_mem_pi hψ hp, rfl⟩).trans (ha.map hφ).sameCurve_axis_beside
  obtain rfl | eq := eq
  · exact key
  · have := key.rev
    rwa [eq, hφ.rev_circle, ← conj_inv, hγ.axis_inv, (hγ.conj hφ).axis_inv, Circle.rev_rev, Circle.rev_rev] at this

theorem IsCurve.sameCurve_act_axis (hγ : T.IsCurve γ) (hφ : IsLift T T φ) :
    (T.act φ (T.axis γ)).SameCurve (T.axis (φ * γ * φ⁻¹)) := by
  rw [act_apply hφ]
  exact hγ.sameCurve_circle_axis hφ

/-- Filling in the puncture turns a curve system into a curve system. -/
theorem IsCurveSystem.isWallSystem (hR : T.IsCurveSystem R) : T.IsWallSystem (T.axis '' R) where
  rev_mem := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨_, hR.inv_mem γ hγ, (hR.isCurve γ hγ).axis_inv⟩
  apply_mem := by
    rintro _ ⟨γ, hγ, rfl⟩ p hp
    obtain ⟨β, same, eq⟩ := (hR.isCurve γ hγ).exists_axis_eq ⟨p, hp, rfl⟩
    exact ⟨β, hR.mem_of_sameCurve hγ same, eq⟩
  not_transverse := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨β, hβ, rfl⟩
    exact hR.not_transverse hγ hβ

/-- Curves that cross on the closed surface also cross on the punctured one. -/
theorem IsCurve.exists_crosses_of_transverse (hγ : T.IsCurve γ) (hδ : T.IsCurve δ)
    (h : (T.axis γ).Transverse (T.axis δ)) : ∃ β, T.SameCurve δ β ∧ Crosses γ β := by
  by_contra! apart
  have hR : T.IsCurveSystem (T.saturate {γ, δ}) := by
    refine isCurveSystem_saturate (by rintro _ (rfl | rfl) <;> assumption) ?_
    rintro _ (rfl | rfl) _ (rfl | rfl) ε hε
    · exact hγ.simple ε hε
    · exact apart _ ⟨ε, hε, rfl⟩
    · refine fun cross => apart _ ⟨ε⁻¹, inv_mem hε, rfl⟩ ((crosses_conj (preservesOrder_of_mem hε)).1 ?_)
      simpa [mul_assoc] using cross.symm
    · exact hδ.simple ε hε
  exact hR.not_transverse (subset_saturate (.inl rfl)) (subset_saturate (.inr rfl)) h

/-! ## The preimage that misses an arc -/

/-- **(8.1), uniqueness.** Curves that miss an arc and are homotopic on the closed surface are equal, or lie beside
it. -/
theorem IsArc.sameCurve_or_mem_pushOffs (ha : T.IsArc a) (hγ : T.IsCurve γ) (hβ : T.IsCurve β) (aγ : T.Avoids γ a)
    (aβ : T.Avoids β a) (h : (T.axis γ).SameCurve (T.axis β)) :
    T.SameCurve γ β ∨ γ ∈ T.pushOffs a ∧ β ∈ T.pushOffs a := by
  obtain ⟨α, same, eq⟩ := hγ.exists_axis_eq h
  exact (ha.sameCurve_of_axis_eq (same.isCurve hγ) hβ (aγ.congr same) aβ eq).imp same.trans
    (.imp_left fun mem => ha.isCurveSystem_pushOffs.mem_of_sameCurve mem same.symm)

/-- The preferred preimage is a curve system. -/
theorem IsWallSystem.isCurveSystem (hW : T.IsWallSystem W) (ha : T.IsArc a) : T.IsCurveSystem (T.curvesOver W a) where
  isCurve _ h := h.1
  inv_mem _ h := ⟨h.1.inv, h.2.1.inv h.1.isHyperbolic, h.1.axis_inv ▸ hW.rev_mem _ h.2.2⟩
  conj_mem γ h δ hδ :=
    have same : T.SameCurve γ (δ * γ * δ⁻¹) := ⟨δ, hδ, rfl⟩
    ⟨same.isCurve h.1, h.2.1.congr same, hW.mem_of_sameCurve h.2.2 (same.axis h.1)⟩
  not_crosses _ h _ k cross := hW.not_transverse _ h.2.2 _ k.2.2 (ha.transverse_of_crosses h.1 k.1 h.2.1 k.2.1 cross)

/-- The preferred preimage contains the two curves beside the arc. -/
theorem IsWallSystem.pushOffs_subset (hW : T.IsWallSystem W) (ha : T.IsArc a) (mem : T.point a ∈ W) :
    T.pushOffs a ⊆ T.curvesOver W a := by
  refine (hW.isCurveSystem ha).saturate_subset fun γ h => ?_
  refine ⟨ha.isCurveSystem_pushOffs.isCurve γ (subset_saturate h), ha.avoids_of_mem_pushOffs (subset_saturate h), ?_⟩
  obtain rfl | rfl := h
  · exact hW.mem_of_sameCurve mem ha.sameCurve_axis_beside
  · exact hW.mem_of_sameCurve (ha.point_swap ▸ hW.rev_mem _ mem) ha.swap.sameCurve_axis_beside

/-- The preferred preimage has a curve over every curve of the system. -/
theorem IsWallSystem.image_curvesOver (hW : T.IsWallSystem W) (ha : T.IsArc a) (mem : T.point a ∈ W) :
    T.axis '' T.curvesOver W a = W := by
  refine Set.Subset.antisymm (by rintro _ ⟨γ, h, rfl⟩; exact h.2.2) fun x hx => ?_
  obtain ⟨γ, hγ, avoids, rfl⟩ := ha.exists_avoids fun y hy => hW.not_transverse x hx y (hW.walls_subset mem hy)
  exact ⟨γ, ⟨hγ, avoids, hx⟩, rfl⟩

/-- A curve system that contains the two curves beside an arc is the preferred preimage of its image. -/
theorem IsCurveSystem.curvesOver_image (hR : T.IsCurveSystem R) (ha : T.IsArc a) (sub : T.pushOffs a ⊆ R) :
    T.curvesOver (T.axis '' R) a = R := by
  have avoids {γ} (h : γ ∈ R) := (ha.avoids_iff (hR.isCurve γ h)).2 fun β hβ => hR.not_crosses β (sub hβ) γ h
  refine Set.Subset.antisymm ?_ fun γ h => ⟨hR.isCurve γ h, avoids h, γ, h, rfl⟩
  rintro β ⟨hβ, aβ, γ, h, eq⟩
  exact (ha.sameCurve_of_axis_eq (hR.isCurve γ h) hβ (avoids h) aβ eq).elim (hR.mem_of_sameCurve h) fun k => sub k.2

/-- A class that respects the systems and the arcs takes the one preferred preimage to the other. -/
theorem IsWallSystem.carries (hW' : T'.IsWallSystem W') (hφ : IsLift T T' φ) (image : ∀ x, hφ.circle x ∈ W' ↔ x ∈ W)
    (same : T'.SameArc (φ • a) a') : Carries φ (T.curvesOver W a) (T'.curvesOver W' a') := by
  refine fun γ => ⟨fun ⟨curve, avoids, mem⟩ => ?_, fun ⟨hγ, avoids, mem⟩ => ?_⟩
  · have hγ : T.IsCurve γ := by simpa [mul_assoc] using curve.conj hφ.inv
    refine ⟨hγ, ?_, (image _).1 (hW'.mem_of_sameCurve mem (hγ.sameCurve_circle_axis hφ).symm)⟩
    have back := same.symm.map hφ.inv
    rw [inv_smul_smul] at back
    simpa [mul_assoc] using avoids.conj_of_sameArc hφ.inv back
  · exact ⟨hγ.conj hφ, avoids.conj_of_sameArc hφ same,
      hW'.mem_of_sameCurve ((image _).2 mem) (hγ.sameCurve_circle_axis hφ)⟩

theorem IsArc.sameArc_of_act_eq (ha : T.IsArc a) (hφ : IsLift T T φ) (fixed : T.act φ (T.point a) = T.point a) :
    T.SameArc (φ • a) a :=
  (point_eq_point_iff (ha.map hφ) ha).1 ((act_point hφ ha).symm.trans fixed)

theorem IsArc.curvesOver_walls (ha : T.IsArc a) : T.curvesOver (T.point a).walls a = T.pushOffs a := by
  refine Set.Subset.antisymm (fun γ h => ?_)
    ((Circle.isWallSystem_walls _).pushOffs_subset ha (Circle.self_mem_walls _))
  have hR := ha.isCurveSystem_pushOffs
  rw [← hR.curvesOver_image ha (Set.Subset.refl _)]
  exact ⟨h.1, h.2.1, hR.isWallSystem.walls_subset
    (hR.isWallSystem.mem_of_sameCurve ⟨_, subset_saturate (.inl rfl), rfl⟩ ha.sameCurve_axis_beside.symm) h.2.2⟩

/-- A class that fixes an arc preserves the two curves beside it. -/
theorem IsArc.preserves_pushOffs_of_act_eq (ha : T.IsArc a) (hφ : IsLift T T φ)
    (fixed : T.act φ (T.point a) = T.point a) : Preserves φ (T.pushOffs a) := by
  rw [← ha.curvesOver_walls]
  refine (Circle.isWallSystem_walls _).carries hφ (fun x => ?_) (ha.sameArc_of_act_eq hφ fixed)
  have := Circle.apply_mem_walls_apply (x := T.point a) (y := x) (act_mem_mod hφ)
  rwa [fixed, act_apply hφ] at this

/-- A curve of an invariant system returns, with its direction, within `T.size` steps. -/
theorem IsWallSystem.exists_period (hW : T.IsWallSystem W) (hg : g ∈ T.mod) (invariant : ∀ x ∈ W, g x ∈ W)
    (hx : x ∈ W) : ∃ n, 0 < n ∧ n ≤ T.size ∧ x.SameCurve ((g ^ n) x) := by
  have mem (n : ℕ) : (g ^ n) x ∈ T.axis '' T.curvesOver W x.chord := by
    rw [hW.image_curvesOver x.isArc (by simpa using hx)]
    induction n with
    | zero => exact hx
    | succ n ih => exact pow_succ' g n ▸ invariant _ ih
  choose γ hγ eq using mem
  obtain ⟨label, spec⟩ := (hW.isCurveSystem x.isArc).exists_label
  obtain ⟨i, j, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (T.size + 1) => label (γ i)) (by simp)
  wlog lt : i.1 < j.1 generalizing i j
  · exact this j i ne.symm same.symm (by have := Fin.val_ne_of_ne ne; omega)
  have := (((spec _ (hγ i) _ (hγ j)).1 same).axis (hγ i).1).apply (inv_mem (pow_mem hg i))
  rw [eq, eq, ← Nat.add_sub_of_le lt.le, pow_add] at this
  exact ⟨j - i, by omega, by omega, by simpa using this⟩

end Triangulation

end MappingClasses
