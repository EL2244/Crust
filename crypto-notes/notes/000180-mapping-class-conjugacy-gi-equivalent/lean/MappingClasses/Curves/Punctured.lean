import MappingClasses.Curves.Orbits

/-!
# The definitions on a punctured surface

On a punctured surface only the trivial deck transformation is contractible. So isotopy, conjugacy, the types of Nielsen
and Thurston and the canonical reduction system, as `Definitions` has them, agree with the simpler notions of
`Cover/Defs` and `Curves/Defs` that the proof uses.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {S : Surface} {f f' : MappingClass} {T : Triangulation} {φ ψ γ δ : Perm Cusp}

theorem Surface.contractible_of_punctured (h : S.closed = false) : S.contractible = ⊥ := by
  simp [Surface.contractible, h]

/-- Two lifts are isotopic if and only if they differ by a deck transformation. -/
theorem Surface.isotopic_of_punctured (h : S.closed = false) (_ : IsLift T S.T φ) (_ : IsLift T S.T ψ) :
    S.Isotopic φ ψ ↔ φ * ψ⁻¹ ∈ S.T.deck := by
  simp only [Isotopic, contractible_of_punctured h, Subgroup.mem_bot, mul_inv_eq_one]
  exact ⟨fun ⟨δ, mem, inner⟩ => S.T.eq_of_conj_eq inner ▸ mem, fun mem => ⟨_, mem, fun _ _ => rfl⟩⟩

theorem Surface.homotopic_of_punctured (h : S.closed = false) : S.Homotopic γ δ ↔ S.T.SameCurve γ δ := by
  simp only [Homotopic, Triangulation.SameCurve, contractible_of_punctured h, Subgroup.mem_bot, mul_inv_eq_one,
    eq_comm (a := δ)]

theorem isConjugator_of_punctured (h : f'.S.closed = false) :
    IsConjugator φ f f' ↔ Conjugates f.S.T f'.S.T φ f.lift f'.lift :=
  have key (hφ : IsLift f.S.T f'.S.T φ) := Surface.isotopic_of_punctured h (hφ.conj f.isLift) f'.isLift
  ⟨fun ⟨hφ, same⟩ => ⟨hφ, (key hφ).1 same⟩, fun ⟨hφ, mem⟩ => ⟨hφ, (key hφ).2 mem⟩⟩

theorem MappingClass.isPeriodic_of_punctured (h : f.S.closed = false) : f.IsPeriodic ↔ f.S.T.IsPeriodic f.lift :=
  exists_congr fun n => and_congr_right' (Surface.isotopic_of_punctured h (f.isLift.pow n) (.one _))

theorem MappingClass.hasFiniteOrbit_of_punctured (h : f.S.closed = false) :
    f.HasFiniteOrbit γ ↔ f.S.T.HasFiniteOrbit f.lift γ := by
  simp only [HasFiniteOrbit, Triangulation.HasFiniteOrbit, Surface.homotopic_of_punctured h]

theorem MappingClass.isPseudoAnosov_of_punctured (h : f.S.closed = false) :
    f.IsPseudoAnosov ↔ f.S.T.IsPseudoAnosov f.lift := by
  simp only [IsPseudoAnosov, Triangulation.IsPseudoAnosov, isPeriodic_of_punctured h, hasFiniteOrbit_of_punctured h]

open Triangulation in
/-- The two descriptions of the canonical reduction system agree, because two curves can be made disjoint exactly if
their axes do not cross. -/
theorem MappingClass.crs_of_punctured (h : f.S.closed = false) : f.crs = f.S.T.crs f.lift := by
  ext γ
  simp only [MappingClass.crs, Triangulation.crs, hasFiniteOrbit_of_punctured h, Surface.CanBeDisjoint,
    Surface.homotopic_of_punctured h]
  refine and_congr_right fun hγ => ⟨fun all δ hδ => ?_, fun all δ hδ => ?_⟩
  · obtain ⟨R, hR, γ', mem, δ', mem', same, same'⟩ := all δ hδ
    exact hR.not_crosses γ (hR.mem_of_sameCurve mem same.symm) δ (hR.mem_of_sameCurve mem' same'.symm)
  have apart {ε} (hε : ε ∈ f.S.T.deck) := all _ (hδ.of_sameCurve f.isLift ⟨ε, hε, rfl⟩)
  refine ⟨f.S.T.saturate {γ, δ}, isCurveSystem_saturate (by simp [hγ.1, hδ.1]) ?_, γ, subset_saturate (.inl rfl), δ,
    subset_saturate (.inr rfl), .refl γ, .refl δ⟩
  rintro _ (rfl | rfl) _ (rfl | rfl) ε hε
  exacts [hγ.1.simple ε hε, apart hε, fun crosses => apart (inv_mem hε)
    (by simpa [mul_assoc] using (crosses_conj (preservesOrder_of_mem hε).inv).2 crosses.symm), hδ.1.simple ε hε]

end MappingClasses
