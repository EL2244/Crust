import BlockCiphers.Standard.Translation.Encryption
import LearningDnf.Encryption
import LearningDnf.Juntas
import LearningDnf.Juntas.Translation
import LearningDnf.Labels
import LearningDnf.Learning
import LearningDnf.NoisyParities
import LearningDnf.OneTerm
import LearningDnf.SearchForJunta
import LearningDnf.SearchForTerm
import Shared.Cryptography.PublicKey.Notions

/-! # The theorems

Hardness of learning gives a way to draw a formula whose labels look random, together with one of its terms. The term
turns the formula's OR into an XOR, which gives a lookup generator, and the labels also make the hint problem hard. These two
ingredients give encryption. -/

namespace LearningDnf
open BlockCiphers.Standard

/-- **Theorem 7.5,** with its conclusion in the terms of the statements. -/
theorem pke_of_generators {β γ : ℝ} (one_lt : 1 < γ) (hints : Hint γ) (generators : LookupGenerators γ) (β_lt : β < γ) : PKE β :=
  (pke_of_encryptionExists (lt_max_of_lt_left one_pos)
    (encryption_of_generators one_lt hints generators (max_lt one_lt β_lt))).mono (le_max_right 1 β)

theorem encryption_from_dnf : EncryptionFromDnf := by
  intro ε pos hard β β_lt
  -- Choose exponents with max(1, β) < γ < γ' < 1 + ε.
  obtain ⟨γ', above, γ'_lt⟩ := exists_between (max_lt (lt_add_of_pos_right 1 pos) β_lt)
  obtain ⟨γ, above, γ_lt⟩ := exists_between above
  obtain ⟨one_lt, β_lt⟩ := max_lt_iff.1 above
  have formulas : SmoothDraws γ' := smooth_draws hard (one_lt.trans γ_lt) γ'_lt
  have generators : LookupGenerators γ := generators_of_draws formulas.draws one_lt γ_lt
  have hints : Hint γ := hint_of_smooth_draws formulas one_lt γ_lt
  exact pke_of_generators one_lt hints generators β_lt

theorem usual_encryption_from_dnf : UsualEncryptionFromDnf := fun ε pos hard =>
  (encryption_from_dnf ε pos hard (1 + ε / 2) (by linarith)).polynomially (by linarith)

theorem encryption_from_decision_trees : EncryptionFromDecisionTrees := fun ε pos hard =>
  encryption_from_dnf ε pos (hard.mono fun _ => decisionTrees_subset_dnfs _)

theorem encryption_from_log_juntas : EncryptionFromLogJuntas := fun ε pos hard =>
  encryption_from_dnf ε pos (hard.mono fun _ => log_juntas_subset_dnfs (NeZero.ne _))

theorem encryption_from_narrow_dnf : EncryptionFromNarrowDnf := by
  intro ε half_lt hard β β_lt
  -- Choose exponents with max(1, β) < γ < 2γ'/3 and γ' < 1 + ε.
  obtain ⟨γ, above, γ_lt⟩ := exists_between (max_lt (show 1 < 2 / 3 * (1 + ε) by linarith) β_lt)
  obtain ⟨γ', lt_γ', γ'_lt⟩ := exists_between (show 3 / 2 * γ < 1 + ε by linarith)
  obtain ⟨one_lt, β_lt⟩ := max_lt_iff.1 above
  have formulas : Draws γ' := draws hard (by linarith) γ'_lt
  have generators : LookupGenerators γ := generators_of_draws formulas one_lt (by linarith)
  have hints : Hint γ := hint_of_draws formulas one_lt (by linarith)
  exact pke_of_generators one_lt hints generators β_lt

theorem encryption_from_juntas : EncryptionFromJuntas := by
  intro δ pos hard
  have juntas : HardJuntas (δ / 2) := hard_juntas pos hard
  exact (encryption_of_hard_juntas (half_pos pos) juntas (hints_of_juntas (half_pos pos) juntas)).encryption

theorem conclusions_are_standard : ConclusionsAreStandard :=
  ⟨fun _ one_lt h => h.polynomially one_lt, fun ⟨p, s, c, E, efficient, secure⟩ =>
    ⟨p, s, c, E, efficient, secure.imp (.of_forall fun _ _ _ h => ⟨h.1.correct, h.2.hides⟩)⟩⟩

end LearningDnf
