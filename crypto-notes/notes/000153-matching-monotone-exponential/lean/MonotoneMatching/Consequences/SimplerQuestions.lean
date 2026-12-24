import MonotoneMatching.LowerBound
import MonotoneMatching.Consequences.SpanInLogSpace
import MonotoneMatching.Consequences.SpanPrograms

/-!
# Corollary 5.2: questions that are simpler than matching

Theorem 4.1(a) applies to every monotone function that accepts the perfect matchings and rejects the graphs with a surplus. Linear
algebra over any field gives such a function, and over `𝔽₂` it asks whether all connected components are even.
-/

namespace MonotoneMatching

/-- **Corollary 5.2(a) and (b).** -/
theorem simpler_questions_are_easy : SimplerQuestionsAreEasy := by
  have easy (F : Type) [Field F] : IsEasy F fun _ => SpansOnes F :=
    ⟨spansOnes_mem_logSpace F, fun _ pos => exists_spanProgram F pos⟩
  exact ⟨easy, by simpa only [IsEasy, graphLanguage, spansOnes_zmod_two] using easy (ZMod 2)⟩

/-- **Corollary 5.2(c).** -/
theorem simpler_questions_lower_bound : SimplerQuestionsLowerBound := by
  obtain ⟨Γ, explicit, hard⟩ := separation_lower_bound
  have span (F : Type) [Field F] : NeedsExponentialSize fun n C => C.DecidesWithin (Γ n) (SpansOnes F) :=
    hard.mono fun _ _ decides => decides.separates_of_spansOnes
  have even : NeedsExponentialSize fun n C => C.DecidesWithin (Γ n) AllComponentsEven :=
    (span (ZMod 2)).mono fun _ _ decides X inside => (decides X inside).trans spansOnes_zmod_two.symm
  exact ⟨Γ, explicit, hard.mono fun _ _ decides => decides.separates, even, span⟩

end MonotoneMatching
