import MappingClasses.Arcs.Coordinates
import MappingClasses.Tracing.Classes
import MappingClasses.Tracing.Curves
import MappingClasses.Sanity.Group

/-!
# The input of the algorithms

The input determines the class, so a reduction that writes down an input has really named a class. On a punctured
surface it depends on nothing else, so it gives an algorithm no hints. Valid inputs can be recognized, so the promise
that an input is valid costs nothing.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Sanity

variable {f f' : MappingClass}

/-- An arc crosses finitely many edges, so `crossings` is a true count. -/
theorem finite_crossings (T : Triangulation) (a b : Cusp) (e : Fin T.size) :
    {p : Cusp × Cusp | T.Over p.1 p.2 e ∧ Linked a b p.1 p.2}.Finite :=
  (finite_farey_linked a b).subset fun _ h => ⟨h.1.farey, h.2⟩

/-- So is each entry of `systemCode`. -/
theorem finite_axes {T : Triangulation} {R : Set (Perm Cusp)} (hR : T.IsCurveSystem R) (x y : Cusp) :
    {γ ∈ R | x ∈ leftOf γ ∧ y ∉ leftOf γ}.Finite :=
  hR.finite_between x y

/-- The coordinates determine the surface and the class. -/
theorem isotopic_of_input_eq (h : f.input = f'.input) : f.S = f'.S ∧ f.S.Isotopic f.lift f'.lift := by
  obtain ⟨⟨T, closed, _⟩, φ, hφ⟩ := f
  obtain ⟨⟨T', closed', _⟩, ψ, hψ⟩ := f'
  simp only [MappingClass.input, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, same⟩ := h
  exact ⟨rfl, isotopic_of_mem ((classCode_eq_iff hφ hψ).1 same)⟩

/-- On a punctured surface the class determines the coordinates. -/
theorem input_eq_iff (punctured : f.S.closed = false) :
    f.input = f'.input ↔ f.S = f'.S ∧ f.S.Isotopic f.lift f'.lift := by
  refine ⟨isotopic_of_input_eq, ?_⟩
  obtain ⟨S, φ, hφ⟩ := f
  obtain ⟨S', ψ, hψ⟩ := f'
  rintro ⟨rfl : S = S', same⟩
  simpa [MappingClass.input] using (classCode_eq_iff hφ hψ).2 ((S.isotopic_of_punctured punctured hφ hψ).1 same)

/-- The coordinates that Theorem 4.1(a) writes out determine the curve system. For the conjugators of Theorem 4.1(b),
this is `classCode_eq_iff`. -/
theorem eq_of_systemCode_eq {T : Triangulation} {R R' : Set (Perm Cusp)} (hR : T.IsCurveSystem R)
    (hR' : T.IsCurveSystem R') (h : T.systemCode R = T.systemCode R') : R = R' := by
  rw [← hR.curves_traceCurves, h, hR'.curves_traceCurves]

/-- One can decide in polynomial time whether an input describes a mapping class. -/
theorem polyDecidable_input : PolyDecidable (Set.range MappingClass.input) := by
  suffices Set.range MappingClass.input = {I : Input | (I.2.1 → I.1.vertices = 1 ∧ 2 ≤ I.1.genus) ∧
      IsLift I.1 I.1 (traceClass I.1 I.1 I.2.2).1 ∧ codeOfClass I.1 I.1 (traceClass I.1 I.1 I.2.2) = I.2.2} by
    rw [this]
    polytime
  refine Set.ext fun I => ⟨?_, fun ⟨closed, lift, code⟩ => ⟨⟨⟨I.1, I.2.1, closed⟩, _, lift⟩, ?_⟩⟩
  · rintro ⟨f, rfl⟩
    obtain ⟨δ, hδ, eq⟩ := f.isLift.traceClass_eq
    have lift := eq ▸ f.isLift.deck_mul hδ
    exact ⟨f.S.of_closed, lift, lift.codeOfClass_eq.trans ((classCode_eq_iff lift f.isLift).2 (by simpa [eq]))⟩
  · rw [MappingClass.input, ← lift.codeOfClass_eq, code]

end Sanity

end MappingClasses
