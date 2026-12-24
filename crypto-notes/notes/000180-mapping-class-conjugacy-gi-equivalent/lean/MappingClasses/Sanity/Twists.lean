import MappingClasses.Closed.Singular.Coordinates
import MappingClasses.Closed.Twists
import MappingClasses.Curves.Punctured

/-!
# Canonical reduction systems

On every surface, closed or punctured, the canonical reduction system of a twist is the curve of the twist. The system
is empty exactly for the periodic and the pseudo-Anosov classes.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Sanity

variable {T : Triangulation} {γ : Perm Cusp}

/-- A surface of genus at least two with one vertex has curves to twist about. -/
theorem exists_isCurve (vertices : T.vertices = 1) (genus : 2 ≤ T.genus) : ∃ γ, T.IsCurve γ :=
  have : T.IsClosed := ⟨vertices, genus⟩
  (Circle.exists_isCurve default).imp fun _ => And.left

/-- Every curve has a Dehn twist. -/
theorem exists_twist (hγ : T.IsCurve γ) : ∃ φ, IsLift T T φ ∧ T.IsTwist γ φ :=
  ⟨_, hγ.isLift_twist, hγ.isTwist_iff.2 rfl⟩

/-- The canonical reduction system of a Dehn twist consists of its curve. -/
theorem crs_twist {f : MappingClass} (hγ : f.S.T.IsCurve γ) (twist : f.S.T.IsTwist γ f.lift) :
    f.crs = {δ | f.S.T.IsCurve δ ∧ (f.S.Homotopic γ δ ∨ f.S.Homotopic γ⁻¹ δ)} := by
  rw [hγ.isTwist_iff] at twist
  ext δ
  cases closed : f.S.closed
  · have curve := hγ.isCurveSystem.isCurve δ
    simpa [f.crs_of_punctured closed, twist, hγ.crs_twist, Surface.homotopic_of_punctured closed, saturate]
      using curve
  have := Surface.isClosed closed
  have walls : f.S.T.closedCrs f.lift = (f.S.T.axis γ).walls := twist ▸ hγ.closedCrs_twist
  refine (f.mem_crs_iff_closed closed).trans (and_congr_right fun hδ => (Set.ext_iff.1 walls _).trans ?_)
  simp [Surface.homotopic_iff_axis closed hγ hδ, Surface.homotopic_iff_axis closed hγ.inv hδ, hγ.axis_inv, Circle.walls,
    and_or_left, exists_or]

/-- **The trichotomy of Nielsen and Thurston.** A class is periodic, or is pseudo-Anosov, or has a canonical curve. -/
theorem crs_eq_empty_iff (f : MappingClass) : f.crs = ∅ ↔ f.IsPeriodic ∨ f.IsPseudoAnosov := by
  cases closed : f.S.closed
  · rw [f.crs_of_punctured closed, f.isPeriodic_of_punctured closed, f.isPseudoAnosov_of_punctured closed,
      Triangulation.crs_eq_empty_iff f.isLift]
  have := Surface.isClosed closed
  rw [f.isPeriodic_iff_closed closed, f.isPseudoAnosov_iff_closed closed, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun none => or_iff_not_imp_left.2 fun infinite => ⟨infinite, fun _ finite => ?_⟩, fun type γ mem => ?_⟩
  · obtain ⟨x, canonical⟩ := closedCrs_nonempty f.isLift infinite finite
    obtain ⟨γ, curve, rfl⟩ := x.exists_isCurve
    exact none γ ((f.mem_crs_iff_closed closed).2 ⟨curve, canonical⟩)
  · have canonical := ((f.mem_crs_iff_closed closed).1 mem).2
    exact type.elim (·.closedCrs_eq_empty.subset canonical) (·.2 _ canonical.1)

end Sanity

end MappingClasses
