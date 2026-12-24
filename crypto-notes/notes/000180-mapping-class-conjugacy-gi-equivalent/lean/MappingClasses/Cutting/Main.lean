import MappingClasses.Cutting.Canonical
import MappingClasses.Cutting.Dissect
import MappingClasses.Curves.Punctured
import MappingClasses.Statements

/-!
# Taking a class of a punctured surface apart

The type, the canonical reduction system and the dissection of a class can be found in polynomial time. The paper takes
the first two from note 000179 on braids. We read the class from its coordinates, test whether it is periodic, and compute
its canonical system. By Fact 6.3(b) it is pseudo-Anosov exactly if it is not periodic and that system is empty.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation

/-- **Theorem 8.10(a) of the note on braids.** One can find the type and the canonical reduction system of a class of a
punctured surface. -/
theorem decomposing_punctured : Decomposing (closed := false) := by
  refine ⟨fun (T, _, code) =>
    let f := traceClass T T code
    let periodic := canFind_isPeriodic.run (T, f)
    let L := canFind_crs.run (T, f)
    (periodic, !periodic && L.isEmpty, canFind_systemCode.run (T, L)), by polytime, fun f punctured => ?_⟩
  obtain ⟨δ, hδ, traced⟩ := f.isLift.traceClass_eq
  simp only [MappingClass.input, f.isPeriodic_of_punctured punctured, f.isPseudoAnosov_of_punctured punctured,
    f.crs_of_punctured punctured, f.S.homotopic_of_punctured punctured]
  generalize traceClass .. = g at traced
  have same : Conjugates f.S.T f.S.T 1 g.1 f.lift := ⟨.one _, by simpa [traced] using hδ⟩
  have hg : IsLift f.S.T f.S.T g.1 := traced ▸ f.isLift.deck_mul hδ
  have periodic := (canFind_isPeriodic.spec (f.S.T, g) hg).trans (same.isPeriodic_iff hg).symm
  have curves := (canFind_crs.spec (f.S.T, g) hg).1.trans
    (LiftsPower.crs_eq ⟨1, one_pos, by simpa using same.mem⟩ f.isLift)
  have system := isCurveSystem_crs f.isLift
  generalize canFind_crs.run _ = L at curves
  have code := canFind_systemCode.spec (f.S.T, L) (by simpa only [curves] using system)
  refine ⟨periodic, ?_, _, system, curves ▸ code, .rfl, fun γ hγ => ⟨γ, hγ, .refl γ⟩, fun _ _ _ _ => id⟩
  have empty : L = [] ↔ f.S.T.curves L = ∅ :=
    ⟨(· ▸ curves_nil), fun eq => List.eq_nil_iff_forall_not_mem.2 fun _ mem => eq.subset (mem_curves mem)⟩
  rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, periodic, List.isEmpty_iff, empty, curves,
    crs_eq_empty_iff f.isLift]
  exact ⟨fun type => type.2.resolve_left type.1, fun type => ⟨type.1, .inr type⟩⟩

/-- One can find the dissection of a class along its canonical reduction system. -/
theorem canFind_dissection : CanFind (fun ((T, f) : Triangulation × Lift) => IsLift T T f.1)
    fun (T, f) (D : Dissection) => ∃ c, D.Dissects T (T.crs f.1) f.1 c := by
  refine canFind_crs.bind ⟨fun ((T, f), L) => Cutting.canFind_dissects.run (T, L, f), by polytime, ?_⟩
  rintro ⟨⟨T, f⟩, L⟩ ⟨hf, curves, -⟩
  simpa only [curves] using Cutting.canFind_dissects.spec (T, L, f)
    ⟨curves ▸ isCurveSystem_crs hf, hf, curves ▸ preserves_crs hf⟩

end MappingClasses
