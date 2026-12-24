import StatisticalDifference.Oracle.Hardness
import StatisticalDifference.Oracle.Protocol

/-!
# Entropy Difference is complete for SZK relative to every oracle

This is Theorem 3.2 with an oracle. One direction lets the upper bound relativize, and the other turns a zero-knowledge proof of
any design into a black-box reduction, to which the lower bound applies.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

variable {ι : Type} [Coded ι] {O : Oracle} {A : PromiseProblem ι}

/-- Polarize the entropy gap, and play the guessing game. -/
theorem HasEntropyGap.inSZKWith (h : HasEntropyGap O A) : InSZKWith O A := by
  obtain ⟨q, hq, yes, no⟩ := h
  obtain ⟨d, hd, polarized⟩ := hq.polarize (u := fun x => codeLength x + 5) (by ptime)
  exact inSZKWith_of_polarized hd (fun x hx => (polarized x).1 (yes x hx)) fun x hx => (polarized x).2 (no x hx)

/-- **Theorem 3.2**, relative to an oracle. -/
theorem inSZKWith_iff_entropy_gap : InSZKWith O A ↔ ∃ X Y : ι → Law Tree, SamplableWith O X ∧ SamplableWith O Y ∧
    (∀ x ∈ A.yes, 1 ≤ (X x).entropy - (Y x).entropy) ∧ ∀ x ∈ A.no, (X x).entropy - (Y x).entropy ≤ -1 := by
  simp only [samplableWith_iff]
  refine ⟨fun h => ?_, fun ⟨X, Y, hX, hY, gap⟩ => HasEntropyGap.inSZKWith ⟨_, ⟨X, Y, hX, hY, fun _ => rfl⟩, gap⟩⟩
  obtain ⟨q, ⟨X, Y, hX, hY, eq⟩, gap⟩ := h.hasEntropyGap
  exact ⟨X, Y, hX, hY, by simpa only [eq] using gap⟩

end StatisticalDifference
