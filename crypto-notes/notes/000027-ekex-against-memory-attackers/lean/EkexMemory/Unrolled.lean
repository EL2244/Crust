import EKEX.Processor.Security
import EkexMemory.Statements.Machines

/-! # A bound for machines is a bound for processors

A processor of `T` steps is unrolled into a machine with `T` accesses and 2¹⁰⁰ gates for each (eKEX's folder Processor). -/

noncomputable section
namespace EkexMemory
open Complexity EKEX Unrolling
set_option synthInstance.maxSize 2000
variable {G : GateSet} {P : Protocol} (I : Implementation P) {n k T : ℕ} {ε : ℝ}

variable (runs : P.runs ≤ 696) (admissible : I.Admissible) (short : k ≤ 260) (steps : 1 ≤ T ∧ T ≤ 2 ^ 132) (sessions : 1 ≤ n ∧ n ≤ 2 ^ 32)
include runs admissible short steps sessions

theorem quantum_advantage_le (E : QuantumProcessor G k (I.Transcript × Option Key)) (addressing : Addressing)
    (bound : ∀ m, ∀ M : QuantumMachine G k (Fin m → I.Transcript) m, M.table = E.table → WithinSteps T M.accesses M.queries M.size m →
      I.advantage (M.strategy addressing) ≤ ε) : sessionAdvantage I (E.strategy addressing T n) ≤ ε + 1 / 2 ^ 186 := by
  obtain ⟨M, table, accesses, queries, size, same⟩ := unroll_quantum (n := min T n) (T := T) (by constructor <;> omega)
    (len_transcript_le I admissible) E addressing
  exact (sessionAdvantage_le I runs sessions.2 (min_le_right T n) (quantum_chance E addressing) fun H x keys =>
    same H _ _ _ (delivers E.toProcessor fun j => (x j, keys j true))).trans (add_le_add (bound _ M table ⟨accesses, queries, size, by omega⟩) le_rfl)

theorem classical_advantage_le (E : ClassicalProcessor k (I.Transcript × Option Key))
    (bound : ∀ m, ∀ M : ClassicalMachine k (Fin m → I.Transcript) m, M.table = E.table → WithinSteps T M.accesses M.queries M.size m →
      I.advantage M.strategy ≤ ε) : sessionAdvantage I (E.strategy T n) ≤ ε + 1 / 2 ^ 186 := by
  obtain ⟨μ, within, same⟩ := unroll_classical (n := min T n) (T := T) (by constructor <;> omega) (len_transcript_le I admissible) E
  refine (sessionAdvantage_le I runs sessions.2 (min_le_right T n) (classical_chance E) (plain := fun H x keys => μ.ex (·.strategy H x keys))
    fun H x keys => same H _ _ _ (delivers E.toProcessor fun j => (x j, keys j true))).trans (add_le_add (advantage_mean_le I μ fun M mem => ?_) le_rfl)
  obtain ⟨table, accesses, queries, size⟩ := within M mem
  exact bound _ M table ⟨accesses, queries, size, by omega⟩

end EkexMemory
