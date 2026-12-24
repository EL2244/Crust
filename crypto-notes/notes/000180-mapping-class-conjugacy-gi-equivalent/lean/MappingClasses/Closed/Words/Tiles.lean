import MappingClasses.Closed.Words.Shades

/-!
# Tiles

Spin the triangulation about the curve that one of its edges `ℓ` closes up to. That is, let each corner of a triangle
slide along the wall on which it lies, to the end of that wall. The ideal triangles that do not collapse are the
*tiles*. `Closed/Singular` shows that they tile the closed surface, and uses them where the paper uses the regions of a
filling pair of curves (Section 8.3).
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable (T : Triangulation)

/-- `a`, `b`, `c` are the corners of a tile, and `p` is the push to the cusp that has slid to `a`. -/
def TileAt (ℓ : Chord) (p : Perm T.Circle) (a b c : T.Circle) : Prop :=
  Ccw a b c ∧ ∃ V x y z, IsRegion (T.pushOffs ℓ) V ∧ FareyTriangle x y z ∧ p = T.push (T.position x) ∧
    (∃ α ∈ walls V, x ∈ leftOf α ∧ T.axis α = a) ∧ (∃ β ∈ walls V, y ∈ leftOf β ∧ T.axis β = b) ∧
      ∃ γ ∈ walls V, z ∈ leftOf γ ∧ T.axis γ = c

variable {T} [T.IsClosed] {ℓ : Chord} {p q : Perm T.Circle} {a b c : T.Circle}

/-- The fundamental group permutes the tiles. -/
theorem TileAt.map (h : T.TileAt ℓ p a b c) (hℓ : T.IsArc ℓ) (hq : q ∈ T.pi) :
    T.TileAt ℓ (q * p) (q a) (q b) (q c) := by
  obtain ⟨order, V, x, y, z, hV, t, rfl, ha, hb, hc⟩ := h
  obtain ⟨δ, hδ, rfl⟩ := mem_pi_iff.1 hq
  have keeps := preservesOrder_of_mem hδ
  have corner {x : Cusp} {a : T.Circle} : (∃ α ∈ walls V, x ∈ leftOf α ∧ T.axis α = a) →
      ∃ α ∈ walls (conjSet δ V), δ x ∈ leftOf α ∧ T.axis α = T.push δ a := fun ⟨α, hα, mem, eq⟩ =>
    ⟨δ * α * δ⁻¹, conjSet_walls keeps ▸ conj_mem_conjSet.2 hα, (apply_mem_leftOf_conj keeps).2 mem,
      eq ▸ (hℓ.isCurveSystem_pushOffs.isCurve α (hV.subset hα.1)).axis_deck_conj hδ⟩
  refine ⟨preservesOrder_of_mem_mod (pi_le_mod hq) order, _, _, _, _,
    preserves_iff.1 (hℓ.isCurveSystem_pushOffs.preserves hδ) ▸ hV.conj keeps, t.map (deck_le_modular hδ), ?_, corner ha,
    corner hb, corner hc⟩
  rw [← push_mul hδ (T.position_mem x)]
  exact push_eq_of_apply_eq (p := ⊤) (mul_mem hδ (T.position_mem x)) (T.position_mem _) (by simp)

/-- The corners of a tile are walls of the room of its triangle. -/
theorem TileAt.exists_shades (h : T.TileAt ℓ p a b c) (hℓ : Farey ℓ.1 ℓ.2) : ∃ x y z, FareyTriangle x y z ∧
    p = T.push (T.position x) ∧ T.shade ℓ (x, y) x = a ∧ T.shade ℓ (x, y) y = b ∧ T.shade ℓ (x, y) z = c := by
  obtain ⟨order, V, x, y, z, hV, t, rfl, ⟨α, hα, hx, rfl⟩, ⟨β, hβ, hy, rfl⟩, γ, hγ, hz, rfl⟩ := h
  have arc := T.isArc_of_farey hℓ
  have hR := arc.isCurveSystem_pushOffs
  obtain ⟨C, hC, -, same⟩ := arc.exists_door (X := (x, y)) t.farey.ne
  have door {ω : Perm Cusp} (hω : ω ∈ walls (regionRight (T.pushOffs ℓ) (T.beside C.swap))) :
      ∃ D ∈ T.arcs {ℓ}, SameRegion (T.arcs {ℓ}) (x, y) D ∧ T.along D = ω := by
    rw [← arc.pushOffs_eq hC, (arc.of_mem_arcs hC).mem_walls_iff_bounds] at hω
    obtain ⟨D, ⟨hD, room⟩, rfl⟩ := hω
    rw [arcs_singleton_eq hC] at hD room
    exact ⟨D, hD, same.symm.trans room, (arc.of_mem_arcs hD).along_eq⟩
  -- Two corners lie on the same side of any wall of the room. If the region were behind that wall, it could not tell
  -- them apart.
  obtain rfl : regionRight (T.pushOffs ℓ) (T.beside C.swap) = V := by_contra fun ne => by
    obtain ⟨ω, ⟨hω, out⟩, -⟩ :=
      hR.existsUnique_wall (hR.isRegion_regionRight (arc.beside_mem_pushOffs (swap_mem_arcs hC))) hV ne
    obtain ⟨η, hη, sub⟩ := hR.exists_wall hV ((hV.inv_mem_iff ω hω.1.1).2 out)
    obtain ⟨D, hD, room, rfl⟩ := door hω
    have hc := arc.of_mem_arcs hD
    have two {X Y : Chord} {α β : Perm Cusp} (hX : X.1 ≠ X.2) (hY : Y.1 ≠ Y.2) (rX : SameRegion (T.arcs {ℓ}) (x, y) X)
        (rY : SameRegion (T.arcs {ℓ}) (x, y) Y) (hα : α ∈ walls V) (hβ : β ∈ walls V) (mX : X.1 ∈ leftOf α)
        (mY : Y.1 ∈ leftOf β) (side : X.1 ∈ leftOf (T.along D) ↔ Y.1 ∈ leftOf (T.along D)) : T.axis α = T.axis β := by
      by_cases on : X.1 ∈ leftOf (T.along D)
      · have step (k : ℤ) : (T.along D ^ (k + 1)) D.1 ∈ leftOf α ↔ (T.along D ^ k) D.1 ∈ leftOf α := by
          have := not_not.1
            (hc.avoids_of_mem_pushOffs ((arc.pushOffs_eq hD).symm ▸ hV.subset hα.1) _ (hc.along_zpow_mem (k + 1)))
          simpa only [zpow_add_one, Perm.mul_apply, hc.along_apply] using this
        have chain (k : ℤ) : (T.along D ^ k) D.1 ∈ leftOf α ↔ D.1 ∈ leftOf α :=
          Int.induction_on k .rfl (fun _ => (step _).trans) fun k ih => by rwa [← step, sub_add_cancel]
        obtain ⟨i, hi⟩ := arc.exists_eq_along_zpow_apply hD hX (rX.symm.trans room) on
        obtain ⟨j, hj⟩ := arc.exists_eq_along_zpow_apply hD hY (rY.symm.trans room) (side.1 on)
        rw [hR.eq_of_mem_walls hV hα hβ (by rwa [hj, chain, ← chain i, ← hi]) mY]
      · have right {p : Cusp} (h : p ∉ leftOf (T.along D)) := sub (hc.isCurve_along.isHyperbolic.mem_leftOf_inv.2 h)
        rw [hR.eq_of_mem_walls hV hα hη mX (right on), hR.eq_of_mem_walls hV hβ hη mY (right (mt side.2 on))]
    have second := T.sameRegion_next hℓ t
    have third := second.trans (sameRegion_next hℓ t.rotate)
    have h₁ := mt (two (X := (x, y)) (Y := (y, z)) t.ccw.ne₁₂ t.ccw.ne₂₃ (.refl _) second hα hβ hx hy) order.ne₁₂
    have h₂ := mt (two (X := (x, y)) (Y := (z, x)) t.ccw.ne₁₂ t.ccw.ne₁₃.symm (.refl _) third hα hγ hx hz) order.ne₁₃
    have h₃ := mt (two (X := (y, z)) (Y := (z, x)) t.ccw.ne₂₃ t.ccw.ne₁₃.symm second third hβ hγ hy hz) order.ne₂₃
    exact h₃ ((not_iff.1 h₁).symm.trans (not_iff.1 h₂))
  have shade {ω : Perm Cusp} {p : Cusp} (hω : ω ∈ walls (regionRight (T.pushOffs ℓ) (T.beside C.swap)))
      (mem : p ∈ leftOf ω) : T.shade ℓ (x, y) p = T.axis ω := by
    obtain ⟨D, hD, room, rfl⟩ := door hω
    rw [shade_eq hℓ hD room mem, (arc.of_mem_arcs hD).axis_along]
  exact ⟨x, y, z, t, rfl, shade hα hx, shade hβ hy, shade hγ hz⟩

end Triangulation

end MappingClasses
