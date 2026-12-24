import MappingClasses.Curves.Regions
import MappingClasses.Pieces.Collapse
import MappingClasses.Pieces.Defs

/-!
# The region of a piece

In `Curves/Regions` a region of the universal cover is described by the set of axes that have it on their right. For a
piece, these are the axes whose left side it collapses. This file translates between the two descriptions. Two collapses
with the same region have the same fibres, and this is what lets us restrict a class (`exists_induces_iff`).
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- The region onto which `c` collapses the universal cover. -/
def regionOf (R : Set (Perm Cusp)) (c : Cusp → Cusp) : Set (Perm Cusp) := {γ ∈ R | ∃ y, leftOf γ ⊆ c ⁻¹' {y}}

/-- Seen from the region `V`, the two cusps belong to the same end. -/
def SameEnd (V : Set (Perm Cusp)) (x y : Cusp) : Prop := x = y ∨ ∃ γ ∈ V, x ∈ leftOf γ ∧ y ∈ leftOf γ

variable {T T' Y Y' : Triangulation} {R R' V : Set (Perm Cusp)} {c c' : Cusp → Cusp} {φ γ : Perm Cusp} {x y z : Cusp}

theorem carries_iff : Carries φ R R' ↔ conjSet φ R = R' := conjSet_eq_iff.symm

theorem sameEnd_conjSet (hφ : PreservesOrder φ) : SameEnd (conjSet φ V) (φ x) (φ y) ↔ SameEnd V x y :=
  φ.injective.eq_iff.or <| Set.exists_mem_image.trans <| exists_congr fun _ =>
    and_congr_right' ((apply_mem_leftOf_conj hφ).and (apply_mem_leftOf_conj hφ))

namespace Triangulation

/-- The region at the centre of a triangle is the one that sees its corners as three different ends. -/
theorem IsCurveSystem.eq_regionAmid_iff (hR : T.IsCurveSystem R) (hV : IsRegion R V) (o : Ccw x y z) :
    V = regionAmid R x y z ↔ ¬ SameEnd V x y ∧ ¬ SameEnd V y z ∧ ¬ SameEnd V z x := by
  constructor
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩ <;> rintro (rfl | ⟨γ, ⟨-, few⟩, _, _⟩) <;> first | tauto | simp at o
  · refine fun ⟨h₁, h₂, h₃⟩ => hV.eq_of_subset (hR.isRegion_regionAmid x y z) fun γ mem => ⟨hV.subset mem, ?_⟩
    have apart {a b} (h : ¬ SameEnd V a b) : ¬ (a ∈ leftOf γ ∧ b ∈ leftOf γ) := fun both => h (.inr ⟨γ, mem, both⟩)
    have := apart h₁; have := apart h₂; have := apart h₃
    grind

namespace IsPiece

variable (h : T.IsPiece R Y c)
include h

theorem reflectsOrder : ReflectsOrder c := fun _ _ _ => h.ccw

/-- Collapsing keeps the order of the cusps that it keeps apart. -/
theorem ccw_of_ne (o : Ccw x y z) (h₁ : c x ≠ c y) (h₂ : c y ≠ c z) (h₃ : c z ≠ c x) : Ccw (c x) (c y) (c z) :=
  h.reflectsOrder.ccw_of_ne o h₁ h₂ h₃

theorem exists_third (ne : x ≠ y) : ∃ w, Ccw x y (c w) := by
  obtain ⟨u, o⟩ := exists_ccw ne.symm
  obtain ⟨w, rfl⟩ := h.surjective u
  exact ⟨w, o.rotate.rotate⟩

/-- Every region contains the centre of a Farey triangle. -/
theorem exists_fareyTriangle : ∃ x y z, FareyTriangle x y z ∧ Ccw (c x) (c y) (c z) := by
  obtain ⟨x, y, e, ne⟩ : ∃ x y, Farey x y ∧ c x ≠ c y := by
    by_contra! flat
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro (h.surjective ⊤) (h.surjective 0)
    refine farey_base.ne (ha ▸ hb ▸ ?_)
    clear hb
    induction farey_connected a b with
    | refl => rfl
    | tail _ e ih => exact ih.trans (flat _ _ e)
  obtain ⟨w, o⟩ := h.exists_third ne
  obtain ⟨x', y', z, t, hx, hy, o⟩ := h.reflectsOrder.exists_fareyTriangle e o
  exact ⟨x', y', z, t, hx ▸ hy ▸ o⟩

/-- The region determines the fibres of the collapse. -/
theorem eq_iff_sameEnd : c x = c y ↔ SameEnd (regionOf R c) x y := by
  refine ⟨fun eq => ?_, ?_⟩
  · obtain ⟨a, cusp⟩ | ⟨γ, mem, side⟩ := h.fibre (c y)
    · exact .inl ((cusp.subset eq : x = a).trans (cusp.subset rfl : y = a).symm)
    · exact .inr ⟨γ, ⟨mem, c y, side.symm.subset⟩, side.subset eq, side.subset rfl⟩
  · rintro (rfl | ⟨γ, ⟨-, u, small⟩, hx, hy⟩)
    exacts [rfl, (small hx).trans (small hy).symm]

/-- A collapse that keeps three cusps apart belongs to the region at their centre. -/
theorem regionOf_eq_regionAmid (o : Ccw (c x) (c y) (c z)) : regionOf R c = regionAmid R x y z := by
  have few {γ u} (small : leftOf γ ⊆ c ⁻¹' {u}) :
      x ∉ leftOf γ ∧ y ∉ leftOf γ ∨ y ∉ leftOf γ ∧ z ∉ leftOf γ ∨ z ∉ leftOf γ ∧ x ∉ leftOf γ := by
    have small : ∀ a ∈ leftOf γ, c a = u := small
    have := o.ne₁₂; have := o.ne₂₃; have := o.ne₁₃
    grind
  refine Set.ext fun γ => and_congr_right fun mem => ⟨fun ⟨u, small⟩ => few small, fun two => ?_⟩
  refine (h.side γ mem).imp fun u either => either.resolve_right fun small => ?_
  have := few small
  simp only [(h.system.isHyperbolic mem).mem_leftOf_inv] at this
  clear few small either
  grind

theorem isRegion : IsRegion R (regionOf R c) :=
  let ⟨x, y, z, _, o⟩ := h.exists_fareyTriangle
  h.regionOf_eq_regionAmid o ▸ h.system.isRegion_regionAmid x y z

theorem regionOf_eq_regionAmid_iff (o : Ccw x y z) : regionOf R c = regionAmid R x y z ↔ Ccw (c x) (c y) (c z) := by
  refine ⟨fun eq => ?_, h.regionOf_eq_regionAmid⟩
  simp only [h.system.eq_regionAmid_iff h.isRegion o, ← h.eq_iff_sameEnd] at eq
  exact h.ccw_of_ne o eq.1 eq.2.1 eq.2.2

/-- The boundary lines of the region are the ends that are sides of curves. -/
theorem mem_walls_iff (hγ : γ ∈ R) : γ ∈ walls (regionOf R c) ↔ ∃ y, c ⁻¹' {y} = leftOf γ := by
  have axis := h.system.isHyperbolic hγ
  obtain ⟨x, hx⟩ := axis.exists_left
  constructor
  · rintro ⟨⟨-, y, small⟩, largest⟩
    obtain ⟨a, cusp⟩ | ⟨β, mem, side⟩ := h.fibre y
    · rw [cusp] at small
      exact (axis.apply_ne x ((small (axis.apply_mem_leftOf.2 hx)).trans (small hx).symm)).elim
    · exact ⟨y, largest β ⟨mem, y, side.symm.subset⟩ (side ▸ small) ▸ side⟩
  · refine fun ⟨y, side⟩ => ⟨⟨hγ, y, side.symm.subset⟩, fun β ⟨mem, u, small⟩ le => ?_⟩
    obtain rfl : u = y := (small (le hx)).symm.trans (side.symm.subset hx)
    exact h.system.eq_of_leftOf_eq mem hγ (Set.Subset.antisymm (side ▸ small) le)

/-- The region lies just to the right of an axis exactly if the left side of that axis is one of its ends. -/
theorem regionOf_eq_regionRight_iff (hγ : γ ∈ R) : regionOf R c = regionRight R γ ↔ ∃ y, c ⁻¹' {y} = leftOf γ := by
  rw [← h.mem_walls_iff hγ, h.system.mem_walls_iff h.isRegion, and_iff_right hγ]

/-- The region reaches out to a cusp exactly if that cusp is an end by itself. -/
theorem regionOf_eq_regionAt_iff : regionOf R c = regionAt R x ↔ c ⁻¹' {c x} = {x} := by
  refine ⟨fun eq => Set.ext fun a => ⟨fun same => ?_, congrArg c⟩, fun cusp => ?_⟩
  · exact (h.eq_iff_sameEnd.1 same).resolve_right fun ⟨γ, mem, _, hx⟩ => (eq ▸ mem).2 hx
  · refine h.isRegion.eq_of_subset (h.system.isRegion_regionAt x) fun γ mem => ⟨mem.1, fun hx => ?_⟩
    have axis := h.system.isHyperbolic mem.1
    exact axis.apply_ne x (cusp.subset (h.eq_iff_sameEnd.2 (.inr ⟨γ, mem, axis.apply_mem_leftOf.2 hx, hx⟩)))

/-- A lift induces a map between two pieces exactly when it takes the one region to the other. -/
theorem exists_induces_iff (h' : T'.IsPiece R' Y' c') (hφ : PreservesOrder φ) (hR : Carries φ R R') :
    (∃ g, Induces c c' φ g) ↔ conjSet φ (regionOf R c) = regionOf R' c' := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨x, y, z, -, o⟩ := h.exists_fareyTriangle
    have o' := h.reflectsOrder.preservesOrder h'.reflectsOrder h.surjective hφ hg o
    rw [← hg, ← hg, ← hg] at o'
    rw [h.regionOf_eq_regionAmid o, h'.regionOf_eq_regionAmid o', conjSet_regionAmid hφ, carries_iff.1 hR]
  · refine fun eq =>
      exists_equiv_of_same_fibres (c' := c' ∘ φ) h.surjective (h'.surjective.comp φ.surjective) fun x y => ?_
    rw [h.eq_iff_sameEnd, ← sameEnd_conjSet hφ, eq]
    exact h'.eq_iff_sameEnd

/-- Two collapses onto the same region differ only in how the piece is triangulated. -/
theorem exists_induces_of_subset (h' : T.IsPiece R Y' c') (le : regionOf R c ⊆ regionOf R c') : ∃ g, Induces c c' 1 g :=
  (h.exists_induces_iff h' .one .one).2 (conjSet_one.trans (h.isRegion.eq_of_subset h'.isRegion le))

end IsPiece

end Triangulation

end MappingClasses
