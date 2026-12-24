import PerfectCorrectness.Oracle.Encryption
import PerfectCorrectness.Oracle.KeyAgreement
import PerfectCorrectness.Statements

/-!
# The half-exponential threshold is no accident (Sections 5 and 10)

We build a world with encryption and without commitments. The oracle's strings are grouped by length into *levels*, which
play the part of the paper's lengths (and have nothing to do with levels of security). The level `ℓ` holds a key exchange
that resists circuits of size `2 ^ ℓ`. A *gap* is a run of levels that are left empty.

1. `Gaps`: since the size bound is not super-half-exponential, there is room for infinitely many gaps among the levels.
2. `Base`: each level outside the gaps has a key exchange that resists small circuits, even after a few changes.
3. `Stages`, `Candidates`: above each gap, a few changes spoil one candidate commitment.
4. `Encryption`: the changes are too few, or too far away, to harm encryption.
5. `Attacks`, `KeyAgreement`: every primitive that never fails contains a candidate commitment, and so is broken.

The paper's random trapdoor permutations are replaced by an ideal key exchange (`Exchange`), and its PSPACE oracle by hints
that are made to measure (`Hints`).
-/

namespace PerfectCorrectness
open Separation

/-- **Theorem 5.1.** -/
theorem less_security_fails_relative_to_an_oracle : LessSecurityFailsRelativeToAnOracle := by
  intro s bound weak
  obtain ⟨θ, pos, gaps, suit⟩ := exists_gaps bound weak
  obtain ⟨B, O, base, reprogrammed, transparent⟩ := gaps.exists_hidesNothing
  exact ⟨O, reprogrammed.hasEncryption base bound pos suit, transparent.no_commitment, transparent.no_perfect_encryption,
    transparent.no_perfect_keyAgreement, transparent.no_injective_oneWayFunction⟩

end PerfectCorrectness
