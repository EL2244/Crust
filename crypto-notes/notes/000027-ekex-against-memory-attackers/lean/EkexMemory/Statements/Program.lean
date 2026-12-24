import EkexMemory.Definitions.Parameters
import EKEX.Definitions.Program

/-! # The protocol can be run, in 402 GB -/

noncomputable section
namespace EkexMemory
open EKEX

/-- **Alice and Bob can run eKEX-402, and a session sends at most 402 GB** on average. The runs of a batch take 834 messages.
The last is Bob's and can carry his salt and tag, and then Alice confirms. (The paper, with other time slots, has 160 + 678 in all.)

The 2⁹⁷ gates for a message, or 2¹⁰⁷ for a batch, are a crude count, for a circuit with fixed wiring that remembers nothing between turns
and decodes by trying all vectors. The 2⁸⁷ queries for the coins count as another 2⁹⁷ gates, so eight batches stay below 2¹¹¹ even if
each message repeats them. This separates the parties from Eve; that a real program takes only hours is a measurement. -/
def ProgramExists : Prop :=
  ∃ I : Implementation eKEX402.protocol,
    I.Admissible ∧ I.TwoParty 834 (2 ^ 97) ∧ I.FewQueries (2 ^ 87) ∧ I.Decodable (2 ^ 87) ∧ I.meanBytes ≤ 402 * 10 ^ 9

end EkexMemory
