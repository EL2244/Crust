import Forrelation.Oracle.Diagonalization
import Forrelation.Oracle.QuantumCircuit
import Forrelation.Oracle.Randomness

/-!
# The oracle (Section 6.5)

The oracle holds one input to Forrelation for each `k` (`Tables`), and the language says which of them are forrelated. The
proof has the paper's three steps.

1. If all these inputs satisfy the promise, the language is in BQP (`QuantumCircuit`, with `Repetition`).
2. A machine of the hierarchy is an AC⁰[p] circuit in the bits of its oracle, and there are countably many machines
   (`Machines`, `Classes`).
3. So the lower bound for circuits lets us choose the inputs to make every machine err (`Diagonalization`).
-/

namespace Forrelation
open Complexity Shared.Quantum

/-- Relative to some oracle, BQP escapes any classes, one for each prime, whose machines are shallow. -/
theorem exists_oracle_escaping {C : ℕ → Lang → Set Lang} (shallow : ∀ p, ShallowClass p (C p)) :
    ∃ O : Lang, ∃ L ∈ BQPWith O, ∀ p : ℕ, p.Prime → L ∉ C p O := by
  choose I _ M shallow covers using shallow
  obtain ⟨O, promised, defeats⟩ := exists_oracle_defeating (M := fun i : Σ p : {p : ℕ // p.Prime}, I p => M i.1 i.2)
    fun i => ⟨_, i.1.2, shallow _ _⟩
  refine ⟨O, forrelatedLengths O, forrelatedLengths_mem_BQP promised, fun p prime member => ?_⟩
  obtain ⟨i, decides⟩ := covers p O _ member
  exact defeats ⟨⟨p, prime⟩, i⟩ decides

/-- **Theorem 1.2.** -/
theorem oracle_separation : OracleSeparation := exists_oracle_escaping fun _ => shallowClass_ModPH

/-- The same for randomized machines that query the hierarchy, since they are shallow too (`Randomness`). -/
theorem oracle_separation_randomized : OracleSeparationRandomized :=
  exists_oracle_escaping fun _ => shallowClass_BPP.comp shallowClass_ModPH

/-- The same for stacks of machines of both kinds. -/
theorem oracle_separation_stacked : OracleSeparationStacked :=
  exists_oracle_escaping fun _ => (shallowClass_ModPH.union shallowClass_BPP).stack

end Forrelation
