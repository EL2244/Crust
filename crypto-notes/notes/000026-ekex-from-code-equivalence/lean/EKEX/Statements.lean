import EKEX.Definitions.Parameters
import EKEX.Definitions.Attackers
import EKEX.Definitions.Program

/-! # What is proved about eKEX

The statements hold whether or not the parties `swap` their roles in half of the runs. -/

noncomputable section
namespace EKEX

/-- The one assumption: plain code equivalence over the field with 37 elements is hard at the 160 listed sizes. -/
def Assumption (G : GateSet) : Prop := ∀ N k P, (N, k, P) ∈ triples → PCE G 37 N k P

/-- **Correctness.** Both parties abort with probability below 2⁻⁶⁴. The probability that exactly one aborts, or that
their keys differ, is below 2⁻²¹⁹. -/
def Correctness : Prop :=
  ∀ swap (I : Implementation (eKEX.protocol swap)), I.Admissible →
    (I.randomSession.pr fun R => R.aliceKey = none ∧ R.bobKey = none) < 1 / 2 ^ 64 ∧
    (I.randomSession.pr fun R => R.aliceKey ≠ R.bobKey) < 1 / 2 ^ 219

/-- **128 bits against quantum circuits** that see up to 2³² sessions. -/
def QuantumSecurity : Prop :=
  ∀ G, Assumption G → ∀ swap (I : Implementation (eKEX.protocol swap)), I.Admissible →
    ∀ n ≤ 2 ^ 32, ∀ eve : QuantumEve G (Fin n → I.Transcript) n, I.advantage eve.strategy ≤ eve.gates / 2 ^ 128

/-- **143 bits against classical circuits** that see up to 2³² sessions. The assumption is still the quantum one. -/
def ClassicalSecurity : Prop :=
  ∀ G, Assumption G → ∀ swap (I : Implementation (eKEX.protocol swap)), I.Admissible →
    ∀ n ≤ 2 ^ 32, ∀ eve : ClassicalEve (Fin n → I.Transcript) n, I.advantage eve.strategy ≤ eve.gates / 2 ^ 143

/-- **Alice and Bob can run eKEX, and a session sends 321 GB** on average. The runs of a batch take 244 messages, and the confirmation
is the 245th. If the roles are swapped, the runs take one more and the tag another.

The 2⁹⁰ gates for a message, or 2⁹⁸ for a batch, are a crude count for a circuit with fixed wiring that remembers nothing between
turns. The 2⁸⁰ queries for the coins count as another 2⁹⁰ gates, so eight batches stay below 2¹⁰² even if each message repeats them. This
separates the parties from an Eve who is a circuit; that a real program takes only hours is a measurement. -/
def ProgramExists : Prop :=
  ∀ swap, ∃ I : Implementation (eKEX.protocol swap),
    I.Admissible ∧ I.TwoParty (244 + swap.toNat) (2 ^ 90) ∧ I.FewQueries (2 ^ 80) ∧ I.Decodable (2 ^ 86) ∧ I.meanBytes ≤ 321 * 10 ^ 9

end EKEX
