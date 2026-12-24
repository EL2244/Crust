import EkexMemory.Memory
import EkexMemory.Numbers.Total
import EkexMemory.Run.Correctness
import EkexMemory.Run.Efficient
import EkexMemory.Security

/-! # The main theorem

The proof has three stages.

1. **One run** hides its bit from observers with up to 2²⁸³ gates (`Numbers.oneRun`). An ideal run does, since the dialogues are balanced
   (Dialogue/), and a real run is changed into an ideal one step by step (Run/). An observer who sees through a mask finds the
   permutations that fix its marked coordinates (Pass/). That is enough to prepare fingerprints, and a collision search among these finds
   every permutation (Fingerprint/). Numbers/ checks that each such solver stays within the assumption.
2. **One batch** then hides Bob's string from an Eve with few queries, even if she has far more gates than queries (Levels/).
3. **A memory** multiplies her gates and adds no query, so the keys of all sessions look random to her (Security.lean). -/

namespace EkexMemory
open EKEX
set_option synthInstance.maxSize 2000

/-- The runs of eKEX-402 have all that the second stage asks for. -/
theorem runs_hide {G : GateSet} (hard : Assumption G) : Of402 eKEX402_valid.model (observers G) where
  runs := rfl
  fewest := rfl
  size := rfl
  balance := rfl
  firstDegree := rfl
  degree := rfl
  hidden := ⟨_, eKEX402_numbers.hidden, eKEX402.pr_hidden eKEX402_numbers.rounds⟩
  kept := eKEX402_numbers.kept_le
  fails := eKEX402_failure.trans (by norm_num)
  short := eKEX402_valid.len_messages
  efficient := eKEX402_valid.efficient
  oneRun := Numbers.oneRun hard

/-! ## Theorem 5.1 -/

theorem correctness : Correctness := eKEX402_correct

theorem classicalProcessorSecurity : ClassicalProcessorSecurity := fun _ hard I admissible E _ pos _ =>
  (runs_hide hard).classical_processor I admissible E pos

theorem quantumProcessorSecurity : QuantumProcessorSecurity := fun _ hard I admissible E _ pos _ =>
  (runs_hide hard).quantum_processor I admissible E pos

theorem quantumAddressSecurity : QuantumAddressSecurity := fun _ hard I admissible E _ pos _ =>
  (runs_hide hard).quantum_address_processor I admissible E pos

theorem classicalCircuitSecurity : ClassicalCircuitSecurity := fun _ hard I admissible _ =>
  (runs_hide hard).classical_circuit I admissible

theorem quantumCircuitSecurity : QuantumCircuitSecurity := fun _ hard I admissible _ =>
  (runs_hide hard).quantum_circuit I admissible

/-! ## The same for large circuits with few queries, and for machines -/

theorem queriesSetTheAdvantage : QueriesSetTheAdvantage := fun _ hard I admissible T pos n few eve queries gates => by
  obtain ⟨circuit⟩ := eve.compiled
  obtain ⟨asked, -, asks⟩ := eve.asks
  have size := eve.watchedSize_le (few.trans (min_le_right ..))
  exact le_div_of_small (I.advantage_le_one (circuit.ordinary asks)) fun small =>
    (runs_hide hard).few_queries I admissible pos small few circuit (circuit.ordinary asks) (quantumQueries_eq eve ▸ queries) (by omega)

theorem classicalMachineSecurity : ClassicalMachineSecurity := fun _ hard I admissible _ pos _ M within =>
  have ⟨_, _, ordinary⟩ := M.ordinary
  le_div_of_small (I.advantage_le_one ordinary) fun small => (runs_hide hard).classical_machine I admissible pos small M within

theorem quantumMachineSecurity : QuantumMachineSecurity := fun _ hard I admissible _ pos _ M within =>
  have ⟨_, _, _, _, ordinary⟩ := M.simulated_classical within.accesses
  le_div_of_small (I.advantage_le_one ordinary) fun small => (runs_hide hard).quantum_machine I admissible pos small M within

theorem quantumAddressMachineSecurity : QuantumAddressMachineSecurity := fun _ hard I admissible _ pos _ M within =>
  have ⟨_, _, _, _, ordinary⟩ := M.simulated_quantum within.accesses
  le_div_of_small (I.advantage_le_one ordinary) fun small => (runs_hide hard).quantum_address_machine I admissible pos small M within

end EkexMemory
