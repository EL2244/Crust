import MappingClasses.Cutting.Restrict
import MappingClasses.Gluing.Turning
import MappingClasses.Leaf.Turning

/-!
# Computing screw numbers

Cut along one curve. A lift that fixes its axis restricts to the two regions beside it. In each of them the axis has
become a cusp, and the translation number on that side is the angle by which the restriction turns about the cusp. So
Lemma 7.5 follows from its counterpart for punctures (`Leaf/Turning`). The paper instead measures both sides at once,
with an arc across the curve. We need no hypothesis on the adjacent pieces, and do not state its bound on the
denominator.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Cutting

variable {T : Triangulation} {γ : Lift} {g : Perm Cusp}

theorem isCurveSystem_single (curve : T.IsCurve γ.1) : T.IsCurveSystem (T.curves [γ]) := by
  simpa [Triangulation.curves, Triangulation.saturate] using curve.isCurveSystem

theorem preserves_single (hg : IsLift T T g) (curve : T.IsCurve γ.1) (fixed : T.SameCurve γ.1 (g * γ.1 * g⁻¹)) :
    Preserves g (T.curves [γ]) :=
  (isCurveSystem_single curve).preserves_of_mapsTo hg fun β ⟨_, mem, same⟩ => by
    obtain rfl := List.mem_singleton.1 mem
    exact ⟨_, mem, same.imp (fixed.trans <| ·.conj hg) fun s => fixed.inv.trans (by simpa [mul_assoc] using s.conj hg)⟩

/-- The least positive power of a class that fixes a curve and each of its sides. -/
def curvePeriod (T : Triangulation) (f γ : Lift) : ℕ :=
  firstTime T.size fun n => canFind_sameCurve.run (T, γ, T.power f n * γ * (T.power f n)⁻¹)

theorem isLeast_curvePeriod {f : Lift} {R : Set (Perm Cusp)} (hR : T.IsCurveSystem R) (hf : IsLift T T f.1)
    (invariant : Preserves f.1 R) (hγ : γ.1 ∈ R) :
    IsLeast {n | 0 < n ∧ T.SameCurve γ.1 (f.1 ^ n * γ.1 * (f.1 ^ n)⁻¹)} (curvePeriod T f γ) :=
  isLeast_firstTime
    (fun n => by simpa [hf.power_eq] using canFind_sameCurve.spec (T, γ, f ^ n * γ * (f ^ n)⁻¹) (hR.isCurve _ hγ))
    (hR.exists_period hf invariant hγ)

end Cutting

/-- For a lift that fixes an axis, one can compute its translation number on the right of the axis. -/
theorem canFind_slides : CanFind
    (fun ((T, g, γ) : Triangulation × Lift × Lift) => IsLift T T g.1 ∧ T.IsCurve γ.1 ∧ Commute g.1 γ.1)
    fun (_, g, γ) (θ : Binary ℚ) => Slides g.1 γ.1 θ.val := by
  refine ⟨fun (T, g, γ) => let (i, y, δ) := canFind_side.run (T, [γ], γ)
    canFind_turning.run (T.piece [γ] i, canFind_induces.run (T, [γ], i, i, δ * g * δ⁻¹), y), by polytime, ?_⟩
  rintro ⟨T, g, γ⟩ ⟨hg, curve, commute⟩
  have h := Cutting.isCurveSystem_single curve
  have hγ : γ.1 ∈ T.curves [γ] := T.mem_curves List.mem_cons_self
  have fixed : g.1 * γ.1 * g.1⁻¹ = γ.1 := mul_inv_eq_of_eq_mul commute
  have invariant := Cutting.preserves_single hg curve (fixed.symm ▸ .refl _)
  have found := canFind_side.spec (T, [γ], γ) ⟨h, hγ⟩
  dsimp only
  generalize canFind_side.run _ = s at found
  obtain ⟨i, y, δ⟩ := s
  obtain ⟨-, hδ, side⟩ := found
  have piece := (h.isPiece i).comp_deck hδ
  replace side : (T.collapse [γ] i ∘ δ.1) ⁻¹' {y} = leftOf γ.1 :=
    Set.ext fun x => (Set.ext_iff.1 side (δ.1 x)).trans (apply_mem_leftOf_conj (T.preservesOrder_of_mem hδ))
  obtain ⟨u, hu, still⟩ := piece.exists_induces_of_keeps hg invariant side fun x => by
    rw [← apply_mem_leftOf_conj hg.preservesOrder (x := x), fixed]
  have hu' : Induces (T.collapse [γ] i) (T.collapse [γ] i) (δ.1 * g.1 * δ.1⁻¹) u := fun x => by simpa using hu (δ.1⁻¹ x)
  obtain rfl := Induces.unique (h.isPiece i).surjective hu'
    (canFind_induces.spec (T, [γ], i, i, δ * g * δ⁻¹) ⟨h, (IsLift.of_mem hδ).conj hg, u, hu'⟩)
  exact (piece.slides_iff hγ side hg commute hu).2 (canFind_turning.spec (_, _, y) ⟨piece.isLift piece hg hu, still⟩)

/-- **Lemma 7.5.** If a class fixes a curve and each of its sides, then its twist coefficient there is rational and can
be computed. -/
theorem canFind_twistsBy : CanFind
    (fun ((T, f, γ) : Triangulation × Lift × Lift) =>
      IsLift T T f.1 ∧ T.IsCurve γ.1 ∧ T.SameCurve γ.1 (f.1 * γ.1 * f.1⁻¹))
    fun (T, f, γ) (θ : Binary ℚ) => T.TwistsBy f.1 γ.1 θ.val := by
  refine ⟨fun (T, f, γ) => let g := canFind_curveConjugator.run (T, f * γ * f⁻¹, γ) * f
    ⟨-(canFind_slides.run (T, g, γ⁻¹)).val - (canFind_slides.run (T, g, γ)).val⟩, by polytime, ?_⟩
  rintro ⟨T, f, γ⟩ ⟨hf, curve, same⟩
  obtain ⟨hδ, back⟩ := canFind_curveConjugator.spec (T, f * γ * f⁻¹, γ) ⟨curve.conj hf, same.symm⟩
  dsimp only
  generalize canFind_curveConjugator.run _ = δ at hδ back
  have commute : Commute (δ.1 * f.1) γ.1 := eq_mul_of_mul_inv_eq (by simpa [mul_assoc] using back)
  exact ⟨δ.1, hδ, commute, _, _,
    (neg_neg (_ : ℚ)).symm ▸ canFind_slides.spec (T, δ * f, γ⁻¹) ⟨hf.deck_mul hδ, curve.inv, commute.inv_right⟩,
    canFind_slides.spec (T, δ * f, γ) ⟨hf.deck_mul hδ, curve, commute⟩, rfl⟩

/-- The screw number of a curve of an invariant system can be computed. -/
theorem canFind_screw : CanFind
    (fun ((T, f, γ) : Triangulation × Lift × Lift) =>
      IsLift T T f.1 ∧ ∃ R, T.IsCurveSystem R ∧ Preserves f.1 R ∧ γ.1 ∈ R)
    fun (T, f, γ) (θ : Binary ℚ) => T.HasScrew f.1 γ.1 θ.val := by
  refine ⟨fun (T, f, γ) => canFind_twistsBy.run (T, T.power f (Cutting.curvePeriod T f γ), γ), by polytime, ?_⟩
  rintro ⟨T, f, γ⟩ ⟨hf, R, hR, invariant, hγ⟩
  have least := Cutting.isLeast_curvePeriod hR hf invariant hγ
  simp only [hf.power_eq]
  generalize Cutting.curvePeriod T f γ = q at least
  have twists := canFind_twistsBy.spec (T, f ^ q, γ) (by simpa using ⟨hf.pow q, hR.isCurve _ hγ, least.1.2⟩)
  exact ⟨q, least, by simpa using twists⟩

end MappingClasses
