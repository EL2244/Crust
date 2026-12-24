import MappingClasses.Cover.Modular

/-!
# Collapsing intervals of the circle

Let a map collapse some intervals of cusps to points. It *keeps* a Farey triangle if the three corners have different
images. The triangles that it flattens onto one chord form a strip. We show that a strip leads to a triangle that is
kept, and that different triangles that are kept have different images.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {α β : Type*} {c : Cusp → α} {c' : Cusp → β} {a b w x y z x' y' z' : Cusp}

/-- Two collapses with the same fibres differ by a bijection. -/
theorem exists_equiv_of_same_fibres (onto : Function.Surjective c) (onto' : Function.Surjective c')
    (same : ∀ x y, c' x = c' y ↔ c x = c y) : ∃ g : α ≃ β, ∀ x, c' x = g (c x) := by
  choose s hs using onto
  choose s' hs' using onto'
  have fwd (x) : c' (s (c x)) = c' x := (same _ _).2 (hs _)
  have bwd (x) : c (s' (c' x)) = c x := (same _ _).1 (hs' _)
  exact ⟨⟨fun u => c' (s u), fun u => c (s' u), fun u => (bwd _).trans (hs u), fun u => (fwd _).trans (hs' u)⟩,
    fun x => (fwd x).symm⟩

variable [LinearOrder α] [LinearOrder β]

/-- The map runs once around the circle, and may pause on the way. -/
def ReflectsOrder (c : Cusp → α) : Prop := ∀ ⦃x y z⦄, Ccw (c x) (c y) (c z) → Ccw x y z

namespace ReflectsOrder

variable (h : ReflectsOrder c)
include h

theorem ccw_of_ne (o : Ccw x y z) (h₁ : c x ≠ c y) (h₂ : c y ≠ c z) (h₃ : c z ≠ c x) : Ccw (c x) (c y) (c z) :=
  (ccw_or_ccw h₁ h₂ h₃.symm).resolve_right fun o' => by by_picture [o, h o']

theorem linked (l : Linked (c a) (c b) (c x) (c y)) : Linked a b x y :=
  l.imp (.imp (h ·) (h ·)) (.imp (h ·) (h ·))

/-- What an order-preserving map induces between two collapsed circles preserves the order too. -/
theorem preservesOrder (h' : ReflectsOrder c') (onto : Function.Surjective c) {φ : Perm Cusp} (hφ : PreservesOrder φ)
    {g : α ≃ β} (hg : ∀ x, c' (φ x) = g (c x)) : PreservesOrder g := by
  intro u v w o
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ := And.intro (onto u) (And.intro (onto v) (onto w))
  have := h'.ccw_of_ne (hφ (h o))
  simp only [hg, g.injective.ne_iff] at this
  exact this o.ne₁₂ o.ne₂₃ o.ne₁₃.symm

/-- The strip on the left of an edge leads to a triangle that is kept, if any third point is kept on that side. -/
theorem exists_fareyTriangle (e : Farey x y) (o : Ccw (c x) (c y) (c w)) :
    ∃ x' y' z, FareyTriangle x' y' z ∧ c x' = c x ∧ c y' = c y ∧ Ccw (c x) (c y) (c z) := by
  refine Farey.induction_towards (b := w) (P := fun x y => Ccw (c x) (c y) (c w) →
    ∃ x' y' z, FareyTriangle x' y' z ∧ c x' = c x ∧ c y' = c y ∧ Ccw (c x) (c y) (c z))
    (fun x y t o => ⟨x, y, w, t, rfl, rfl, o⟩) (fun x y z t towards ih o => ?_) (fun x y z t towards ih o => ?_)
    e (h o) o
  · by_cases flat : c z = c y
    · exact flat ▸ ih (flat ▸ o)
    refine ⟨x, y, z, t, rfl, rfl, h.ccw_of_ne t.ccw o.ne₁₂ (Ne.symm flat) fun eq => ?_⟩
    by_picture [t.ccw, towards, h (eq ▸ o : Ccw (c z) (c y) (c w))]
  · by_cases flat : c z = c x
    · exact flat ▸ ih (flat ▸ o)
    refine ⟨x, y, z, t, rfl, rfl, h.ccw_of_ne t.ccw o.ne₁₂ (fun eq => ?_) flat⟩
    by_picture [t.ccw, towards, h (eq ▸ o : Ccw (c x) (c z) (c w))]

/-- A triangle that is kept is determined by its image. -/
theorem corner_eq (t : FareyTriangle x y z) (t' : FareyTriangle x' y' z') (o : Ccw (c x) (c y) (c z)) (hx : c x' = c x)
    (hy : c y' = c y) (hz : c z' = c z) : x' = x := by
  have order {a b d} (ha : c a = c x) (hb : c b = c y) (hd : c d = c z) : Ccw a b d := h (by rwa [ha, hb, hd])
  by_picture [order rfl rfl hz, order hx rfl hz, t.farey.not_linked t'.rotate.rotate.farey, order rfl hy hz,
    t'.ccw, order rfl hy rfl, order hx hy rfl, t'.farey.not_linked t.rotate.rotate.farey]

/-- So a symmetry of the tessellation that moves nothing after the collapse is trivial. -/
theorem eq_one (t : FareyTriangle x y z) (o : Ccw (c x) (c y) (c z)) {γ : Perm Cusp} (hγ : γ ∈ modular)
    (still : ∀ x, c (γ x) = c x) : γ = 1 :=
  modular.eq_one hγ t.farey.ne (h.corner_eq t (t.map hγ) o (still _) (still _) (still _))
    (h.corner_eq t.rotate (t.map hγ).rotate o.rotate (still _) (still _) (still _))

end ReflectsOrder

end MappingClasses
