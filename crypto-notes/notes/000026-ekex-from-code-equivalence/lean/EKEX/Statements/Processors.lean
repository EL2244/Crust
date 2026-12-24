import EKEX.Statements
import EKEX.Definitions.Program
import EKEX.Definitions.Processor

/-! # Attackers with memory (Theorem 22.3)

Eve is a processor with 2²⁶⁰ cells of memory. She runs for `T` steps, and each cell that is filled at the start counts as one more.
The assumption is still about circuits, and simulating her memory costs about half of the bits.

The simulation visits all transcripts in every step, so here their length matters, and we limit how much of a session is written into her
memory. For an implementation of 321 GB, such as that of `ProgramExists`, this is all of it (`CompactShowsAll`). For a longer encoding the two
theorems cover only an Eve who is shown a digest. -/

noncomputable section
namespace EKEX
open Complexity

/-- A session is written to consecutive cells, of 8 bytes each. It takes at most 322 GB if it has no second batch, and at most eight
times that in any case. -/
def Implementation.Compact {P : Protocol} (I : Implementation P) {cells : ℕ} (format : I.Transcript × Option Key → Delivery cells) :
    Prop :=
  ∀ transcript key, ∃ used : ℕ, (∀ i, (format (transcript, key) i).isSome ↔ i < used) ∧
    8 * used ≤ (if transcript 1 = none then 1 else 8) * (322 * 10 ^ 9)

/-- **67 bits against a classical processor.** -/
def ClassicalProcessorSecurity : Prop :=
  ∀ G, Assumption G → ∀ swap (I : Implementation (eKEX.protocol swap)), I.Admissible →
    ∀ E : ClassicalProcessor 260 (I.Transcript × Option Key), I.Compact E.format → ∀ T ≥ 1, ∀ n ≤ 2 ^ 32,
      sessionAdvantage I (E.strategy T n) ≤ (T + E.table.used) / 2 ^ 67

/-- **62 bits against a quantum processor** with classical addresses. -/
def QuantumProcessorSecurity : Prop :=
  ∀ G, Assumption G → ∀ swap (I : Implementation (eKEX.protocol swap)), I.Admissible →
    ∀ E : QuantumProcessor G 260 (I.Transcript × Option Key), I.Compact E.format → ∀ T ≥ 1, ∀ n ≤ 2 ^ 32,
      sessionAdvantage I (E.strategy .classical T n) ≤ (T + E.table.used) / 2 ^ 62

/-- Compactness hides nothing from Eve. An implementation of 321 GB has a compact format, within the limits of a processor, that shows her
every bit of the transcript and the key at a fixed place. A cell that is not written stands for zeros. -/
def CompactShowsAll : Prop :=
  ∀ P (I : Implementation P), I.meanBytes ≤ 321 * 10 ^ 9 →
    ∃ cells ≤ 2 ^ 57, ∃ format : I.Transcript × Option Key → Delivery cells, HasCirc format (2 ^ 80) ∧ I.Compact format ∧
      ∀ j, ∃ i b, ∀ (R : I.Result) key, (format (R.transcript, key) i).elim false (· b) = wiresOf (R.transcript, key) j

end EKEX
