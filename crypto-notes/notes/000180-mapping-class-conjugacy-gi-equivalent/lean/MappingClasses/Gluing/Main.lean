import MappingClasses.Gluing.Criterion
import MappingClasses.Gluing.Dissects
import MappingClasses.Gluing.Glue

/-!
# The criterion for conjugacy on punctured surfaces

A conjugator takes one canonical reduction system to the other, and so matches the ends. Conversely, a matching tells us
how to choose conjugators between the pieces and how to twist between them, and we glue them together.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- A class that takes curves to curves takes pieces to pieces. -/
theorem Dissection.Dissects.exists_restricts {D D' : Dissection} {T T' : Triangulation} {R R' : Set (Perm Cusp)}
    {f f' ψ : Perm Cusp} {c c'} (h : D.Dissects T R f c) (h' : D'.Dissects T' R' f' c') (hψ : IsLift T T' ψ)
    (carries : Carries ψ R R') (i : Fin D.count) :
    ∃ j u a, h.cutsInto.atlas.Restricts h'.cutsInto.atlas hψ.deckEquiv i j u a :=
  let ⟨j, u, _, δ, hδ, induces⟩ := Cut.exists_restricts h.cut h'.cut hψ carries i
  ⟨j, u, ⟨δ, hδ⟩⁻¹, (h.cutsInto.restricts_iff h'.cutsInto hψ).2 induces⟩

/-- **Lemma 7.7.** Two classes are conjugate if and only if their dissections along their canonical reduction systems
match. -/
theorem exists_conjugates_iff_matches {D D' : Dissection} {T T' : Triangulation} {f f' : Perm Cusp} {c c'}
    (h : D.Dissects T (T.crs f) f c) (h' : D'.Dissects T' (T'.crs f') f' c') :
    (∃ ψ, Conjugates T T' ψ f f') ↔ D.Matches D' := by
  constructor
  · rintro ⟨ψ, conj⟩
    have carries := conj.carries_crs h.isLift
    exact h.describes.matches_of_conj h'.describes (Ψ := conj.isLift.deckEquiv) (z := ⟨_, conj.mem⟩)
      (fun γ => Subtype.ext (by simp [mul_assoc])) (h.exists_restricts h' conj.isLift carries)
      (h'.exists_restricts h conj.isLift.inv carries.inv)
  · rintro ⟨η, matching⟩
    obtain ⟨σ, ψ, P, glue, conjugates⟩ := h.describes.exists_isGluing h'.describes matching
    obtain ⟨φ, lift, seams⟩ := h.cutsInto.exists_isLift_hasSeams h'.cutsInto glue
    obtain ⟨z, inner⟩ := conjugates lift.deckEquiv.toMonoidHom seams
    have eq : φ * f = z.1 * f' * φ := T.eq_of_conj_eq fun γ hγ => by
      simpa [mul_assoc] using congrArg Subtype.val (inner ⟨γ, hγ⟩)
    exact ⟨φ, lift, by simp [eq]⟩

end MappingClasses
