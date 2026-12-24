import MappingClasses.Gluing.Coefficient
import MappingClasses.Pieces.Basic

/-!
# The twist coefficient, read off the two adjacent pieces

When a piece is regarded as a punctured surface, each boundary line of its region is collapsed to a cusp. This keeps the
order along the line. So the translation number on one side of a curve becomes the angle by which the restriction to the
piece on that side turns about a puncture.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T Y : Triangulation} {R : Set (Perm Cusp)} {c : Cusp → Cusp} {g u γ : Perm Cusp} {y : Cusp} {θ : ℚ}

/-- A lift slides along a boundary line of a region as far as its restriction turns about the cusp. -/
theorem Triangulation.IsPiece.slides_iff (h : T.IsPiece R Y c) (hγ : γ ∈ R) (side : c ⁻¹' {y} = leftOf γ)
    (hg : IsLift T T g) (comm : Commute g γ) (hu : Induces c c g u) : Slides g γ θ ↔ Y.Turns u y θ := by
  have axis := h.system.isHyperbolic hγ
  have fibre {x : Cusp} : c x = y ↔ x ∈ leftOf γ := Set.ext_iff.1 side x
  have keeps {x : Cusp} := apply_mem_leftOf_of_commute (x := x) hg.preservesOrder comm
  have loop := h.induces_loop_of_side hγ side
  refine ⟨fun slides => ?_, fun turns p hp x hx => ?_⟩
  · obtain ⟨p, x, -, hp, hx⟩ := axis.exists_farey
    have lift := h.isLift h hg hu
    have fixed : u y = y := (congrArg u (fibre.2 hp).symm).trans ((hu p).symm.trans (fibre.2 (keeps.2 hp)))
    exact .of_translates lift fixed (mt fibre.1 hx) ((slides p hp x hx).map
      (axis.isLineMap_right hg.preservesOrder comm hp) (lift.isLineMap fixed) hx (mt fibre.1 hx) (fun x _ => loop x)
      (fun x _ => hu x) fun _ _ _ _ order => h.ccw (fibre.2 hp ▸ order))
  · exact (turns.translates (c x) (mt fibre.1 hx)).comap (s := Set.univ) trivial (fun _ => .rfl) (fun _ _ => trivial)
      (fun x _ => loop x) (fun x _ => hu x) fun _ _ _ _ order => h.ccw (fibre.2 hp ▸ order)

end MappingClasses
