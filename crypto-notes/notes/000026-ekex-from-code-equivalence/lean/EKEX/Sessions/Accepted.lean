import EKEX.Definitions.Session

/-! # Accepted batches -/

noncomputable section
namespace EKEX

/-- The number of kept runs is in the allowed range, and the parties' bits differ in at most four of them. Unless two
strings have the same tag, these are exactly the batches that give a key. -/
def Protocol.Accepts (P : Protocol) (B : Batch P.Messages P.runs) : Prop :=
  P.fewest ≤ B.keptCount ∧ B.keptCount ≤ P.most ∧ hammingDist B.bobString B.aliceString ≤ 4

instance (P : Protocol) : DecidablePred P.Accepts := fun _ => inferInstanceAs (Decidable (_ ∧ _))

end EKEX
