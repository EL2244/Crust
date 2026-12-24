import ShannonKEM.Quantum.Evaluation.Assumption
import ShannonKEM.Quantum.Evaluation.Baselines
import ShannonKEM.Quantum.Facts
import ShannonKEM.Quantum.Solver
/-!
# The quantum theorems for the three parameter sets

Let `t²` be the probability that key search succeeds. Each proof divides the range of `t` at some `2^-s`, and
chooses a solver for the key and one for the slots on either side. Where there is room, one choice serves
on both sides, and for both deep (`true`) and shallow (`false`) attackers. `hasSteps`, in
`Quantum/Evaluation/Assumption`, turns the solvers into bounds on the hybrid steps, and
`Quantum/Evaluation/Comparison` turns these into the theorem. The numbers come from a search and need no trust.

Take the first theorem, for `t ≥ 1/2`. A run for a slot step has the overhead 1.58² = 2.5, so by
`slots_large_level1` these steps cost 0.12 · 1.58 t = 0.19 t. The key steps cost 0.0208 t. The advantage is
at most (2 (0.19 + 0.0208) + 0.01) t, which is below t / 2.
-/
namespace ShannonKEM.KEM
open QuantumLevel
set_option exponentiation.threshold 600

/-- Uses two solvers for `t` between `low` and `high`. The numbers `e` and `δ` of each are those of
`Covers`. No baseline has more than 472 bits, which leaves a label for every run. -/
local macro "solvers% " level:ident key:ident slots:ident low:term:max high:term:max
    eA:term:max eB:term:max δA:term:max δB:term:max : term => `(
  ⟨_, _, hasSteps $level (IsSpecified.facts $level) (SD.baseline_between _ 0 472 (by decide +kernel))
      (SD.baseline_between _ 0 472 (by decide +kernel)) $key $slots $low $high $eA $eB $δA $δB (by norm_num)
      (by (try cases ‹Bool›) <;> decide +kernel),
    by (try cases ‹Bool›) <;> norm_num [guess, queryBits, quantumLevel1, quantumLevel3, quantumLevel5]⟩)

private theorem specified1 : quantumLevel1.IsSpecified := .inl rfl
private theorem specified3 : quantumLevel3.IsSpecified := .inr (.inl rfl)
private theorem specified5 : quantumLevel5.IsSpecified := .inr (.inr rfl)

/-! ## ShannonKEM-1 -/

theorem general_level1 : quantumLevel1.ResistsGeneralAttackers 1 48 :=
  general specified1 specified1.facts fun deep => ⟨1,
    solvers% specified1 key_large_level1 slots_large_level1 (1 / 2 ^ 1) 1
      11.3 1.58 0.0208 0.19,
    solvers% specified1 key_level1 slots_level1 0 (1 / 2 ^ 1)
      27.7 1.6 0.0374 0.235⟩

theorem general_many_level1 : quantumLevel1Short.ResistsGeneralAttackers (2 ^ 20) 17 :=
  general_many specified1 specified1.facts fun deep => ⟨1,
    solvers% specified1 key_many_level1 slots_many_level1 (1 / 2 ^ 1) 1
      2.27 0.0484 2.11e-6 3.53e-6,
    solvers% specified1 key_many_level1 slots_many_level1 0 (1 / 2 ^ 1)
      2.27 0.0484 2.11e-6 3.65e-6⟩

theorem one_circuit_level1 : quantumLevel1.ResistsOneCircuitAttackers 1 40 :=
  one_circuit specified1 specified1.facts 1 (by norm_num) fun deep => ⟨1,
    solvers% specified1 key_level1 slots_level1 (1 / 2 ^ 1) 2
      1.73 0.1 0.00234 0.0147,
    solvers% specified1 key_level1 slots_level1 0 (2 / 2 ^ 1)
      1.73 0.1 0.00234 0.0147⟩

theorem one_circuit_many_level1 : quantumLevel1Short.ResistsOneCircuitAttackers (2 ^ 20) 27 :=
  one_circuit specified1 specified1.facts 1024 (by norm_num) fun
    | false => ⟨14,
      solvers% specified1 key_many_level1 slots_many_large_level1 (1 / 2 ^ 14) 2
        70.6 1.24 6.55e-5 8.09e-5,
      solvers% specified1 key_many_level1 slots_many_level1 0 (2 / 2 ^ 14)
        70.6 1.24 6.55e-5 9.02e-5⟩
    | true => ⟨13,
      solvers% specified1 key_many_level1 slots_many_large_level1 (1 / 2 ^ 13) 2
        72.4 1.54 6.71e-5 1.01e-4,
      solvers% specified1 key_many_level1 slots_many_level1 0 (2 / 2 ^ 13)
        72.4 1.55 6.71e-5 1.13e-4⟩

/-! ## ShannonKEM-3 -/

theorem general_level3 : quantumLevel3.ResistsGeneralAttackers 1 65 :=
  general specified3 specified3.facts fun deep => ⟨1,
    solvers% specified3 key_large_level3 slots_large_level3 (1 / 2 ^ 1) 1
      11.7 1.55 0.0225 0.2,
    solvers% specified3 key_level3 slots_level3 0 (1 / 2 ^ 1)
      45.3 1.6 0.0575 0.285⟩

theorem general_many_level3 : quantumLevel3.ResistsGeneralAttackers (2 ^ 20) 34 :=
  general_many specified3 specified3.facts fun deep => ⟨50,
    solvers% specified3 key_many_level3 slots_many_level3 (1 / 2 ^ 50) 1
      2.53 0.0498 2.2e-6 2.95e-6,
    solvers% specified3 key_many_level3 slots_many_level3 0 (1 / 2 ^ 50)
      2.53 0.0498 4.33e-5 1.12e-5⟩

theorem one_circuit_level3 : quantumLevel3.ResistsOneCircuitAttackers 1 55 :=
  one_circuit specified3 specified3.facts 1 (by norm_num) fun deep => ⟨1,
    solvers% specified3 key_level3 slots_level3 (1 / 2 ^ 1) 2
      1.42 0.0498 0.00181 0.00885,
    solvers% specified3 key_level3 slots_level3 0 (2 / 2 ^ 1)
      1.42 0.0498 0.00181 0.00885⟩

theorem one_circuit_many_level3 : quantumLevel3.ResistsOneCircuitAttackers (2 ^ 20) 44 :=
  one_circuit specified3 specified3.facts 1024 (by norm_num) fun
    | false => ⟨1,
      solvers% specified3 key_many_level3 slots_many_large_level3 (1 / 2 ^ 1) 2
        39.4 0.757 3.43e-5 3.97e-5,
      solvers% specified3 key_many_level3 slots_many_level3 0 (2 / 2 ^ 1)
        39.4 0.772 5.51e-5 4.69e-5⟩
    | true => ⟨23,
      solvers% specified3 key_many_level3 slots_many_large_level3 (1 / 2 ^ 23) 2
        80.8 1.57 7.02e-5 8.22e-5,
      solvers% specified3 key_many_level3 slots_many_level3 0 (2 / 2 ^ 23)
        80.8 1.6 8.24e-5 9.52e-5⟩

/-! ## ShannonKEM-5 -/

theorem general_level5 : quantumLevel5.ResistsGeneralAttackers 1 95 :=
  general specified5 specified5.facts fun deep => ⟨1,
    solvers% specified5 key_large_level5 slots_large_level5 (1 / 2 ^ 1) 1
      12.1 1.66 0.0206 0.207,
    solvers% specified5 key_level5 slots_level5 0 (1 / 2 ^ 1)
      73.6 1.73 0.0727 0.308⟩

theorem general_many_level5 : quantumLevel5.ResistsGeneralAttackers (2 ^ 20) 62 :=
  general_many specified5 specified5.facts fun
    | false => ⟨1,
      solvers% specified5 key_many_level5 slots_many_level5 (1 / 2 ^ 1) 1
        0.758 0.0137 3.63e-7 4.96e-7,
      solvers% specified5 key_many_level5 slots_many_level5 0 (1 / 2 ^ 1)
        0.758 0.0137 8.64e-5 2.75e-6⟩
    | true => ⟨1,
      solvers% specified5 key_many_level5 slots_many_level5 (1 / 2 ^ 1) 1
        2.2 0.0381 1.06e-6 1.38e-6,
      solvers% specified5 key_many_level5 slots_many_level5 0 (1 / 2 ^ 1)
        2.2 0.0381 8.64e-5 3.03e-6⟩

theorem one_circuit_level5 : quantumLevel5.ResistsOneCircuitAttackers 1 84 :=
  one_circuit specified5 specified5.facts 1 (by norm_num) fun deep => ⟨1,
    solvers% specified5 key_level5 slots_level5 (1 / 2 ^ 1) 2
      1.63 0.0381 0.00161 0.00677,
    solvers% specified5 key_level5 slots_level5 0 (2 / 2 ^ 1)
      1.63 0.0381 0.00162 0.00677⟩

theorem one_circuit_many_level5 : quantumLevel5.ResistsOneCircuitAttackers (2 ^ 20) 73 :=
  one_circuit specified5 specified5.facts 1024 (by norm_num) fun
    | false => ⟨1,
      solvers% specified5 key_many_level5 slots_many_large_level5 (1 / 2 ^ 1) 2
        34.3 0.616 1.64e-5 1.92e-5,
      solvers% specified5 key_many_level5 slots_many_level5 0 (2 / 2 ^ 1)
        34.3 0.616 8.79e-5 2.25e-5⟩
    | true => ⟨1,
      solvers% specified5 key_many_level5 slots_many_large_level5 (1 / 2 ^ 1) 2
        99.4 1.68 4.75e-5 5.24e-5,
      solvers% specified5 key_many_level5 slots_many_level5 0 (2 / 2 ^ 1)
        99.4 1.73 9.86e-5 6.26e-5⟩

/-! ## All together -/

theorem general_quantum_attackers : GeneralQuantumAttackers :=
  ⟨general_level1, general_many_level1, general_level3, general_many_level3,
    general_level5, general_many_level5⟩

theorem one_circuit_attackers : OneCircuitAttackers :=
  ⟨one_circuit_level1, one_circuit_many_level1, one_circuit_level3, one_circuit_many_level3,
    one_circuit_level5, one_circuit_many_level5⟩

theorem one_level_lower : OneLevelLower :=
  ⟨general_level3.lower (by decide), general_many_level3.lower (by decide),
    general_level5.lower (by decide), general_many_level5.lower (by decide)⟩

theorem quantum_baselines : QuantumBaselines := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact SD.baseline_between _ _ _ (by decide +kernel)

end ShannonKEM.KEM
