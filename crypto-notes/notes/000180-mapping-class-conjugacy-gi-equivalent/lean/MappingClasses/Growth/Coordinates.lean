import MappingClasses.Growth.Main
import MappingClasses.Curves.Punctured
import MappingClasses.Statements

/-!
# Conjugating pseudo-Anosov classes, in coordinates

We trace the two classes from their coordinates, list the conjugators, and write down the coordinates of those.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

/-- **Theorem 8.10(c) of note 000179 on braids.** On punctured surfaces, one can list the conjugators between two
pseudo-Anosov classes, up to powers of the first. -/
theorem conjugatingPseudoAnosov_punctured : ConjugatingPseudoAnosov false := by
  refine ⟨fun ((T, _, code), (T', _, code')) =>
    (canFind_conjugators.run (T, traceClass T T code, T', traceClass T' T' code')).map (codeOfClass T T'), by polytime,
    fun f f' punctured punctured' anosov _ => ?_⟩
  obtain ⟨δ, hδ, traced⟩ := f.isLift.traceClass_eq
  obtain ⟨δ', hδ', traced'⟩ := f'.isLift.traceClass_eq
  simp only [MappingClass.input, isConjugator_of_punctured punctured']
  generalize traceClass f.S.T f.S.T _ = g at traced ⊢
  generalize traceClass f'.S.T f'.S.T _ = g' at traced' ⊢
  have same : g.1 * f.lift⁻¹ ∈ f.S.T.deck := by simpa [traced] using hδ
  have conjugates {ψ} : Conjugates f.S.T f'.S.T ψ g.1 g'.1 ↔ Conjugates f.S.T f'.S.T ψ f.lift f'.lift :=
    ⟨fun h => h.congr (by simpa [traced] using hδ) (by simpa [traced'] using hδ'),
      fun h => h.congr same (by simpa [traced'] using hδ')⟩
  obtain ⟨sound, complete⟩ := canFind_conjugators.spec (f.S.T, g, f'.S.T, g')
    ⟨traced ▸ f.isLift.deck_mul hδ, traced' ▸ f'.isLift.deck_mul hδ',
      ((MappingClass.isPseudoAnosov_of_punctured punctured).1 anosov).conj f.isLift
        ((Conjugates.refl _ f.lift).congr (by simp) same)⟩
  generalize canFind_conjugators.run (f.S.T, g, f'.S.T, g') = L at sound complete ⊢
  refine ⟨L.map (·.1), ?_, List.forall_mem_map.2 fun φ mem => conjugates.1 (sound φ mem), fun ψ hψ => ?_⟩
  · rw [List.map_map]
    exact List.map_congr_left fun φ mem => (sound φ mem).isLift.codeOfClass_eq
  obtain ⟨φ, mem, t, power⟩ := complete ψ (conjugates.2 hψ)
  refine ⟨φ.1, List.mem_map_of_mem mem, t, ?_⟩
  rw [Surface.isotopic_of_punctured punctured' hψ.isLift ((sound φ mem).isLift.mul (f.isLift.zpow t))]
  simpa [mul_assoc] using mul_mem power ((sound φ mem).isLift.conj_mem (f.isLift.zpow_mul_inv_mem same t))

end MappingClasses
