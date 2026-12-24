import NoAdvice.General.Regimes
import NoAdvice.Translation.Encryption
import NoAdvice.Translation.Obfuscation

/-! # The conclusions, in the terms of the statements -/

namespace NoAdvice.Paper

/-- An assumption gives the conclusions of the paper if it implies a working assumption that gives their working
form. -/
theorem GivesPublicKeys.of_working {Hard Hard' : (ℕ → ℕ) → Prop} (h : NoAdvice.GivesPublicKeys Hard')
    (imp : ∀ T, Hard T → Hard' fun u => T (2 ^ u)) : Paper.GivesPublicKeys Hard := by
  refine ⟨fun hard => (h.1 (hardAgainst_polynomial fun j => imp _ (hard j))).imp .of_working .of_working,
    fun δ pos hard => ?_⟩
  obtain ⟨r, pos, hard⟩ := hardAgainst_subexponential pos (imp _ hard)
  exact (h.2 r pos hard).imp .of_working .of_working

end NoAdvice.Paper
