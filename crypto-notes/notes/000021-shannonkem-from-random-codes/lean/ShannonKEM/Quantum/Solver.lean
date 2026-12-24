import ShannonKEM.Quantum.Solver.Numbers
import ShannonKEM.Statements.Quantum
/-!
# The square-root bounds for the three parameter sets

A test that told syndromes from uniform vectors would find the errors in a longer code. The folder
`Solver` proves this as the paper's section "One hybrid step, from a longer code" does.

* The solver guesses which columns to drop. If it drops an error, the test sees a uniform vector, and
  otherwise a syndrome (`Trial`). Recombining rows makes its one instance look like many (`BlockMixing`).
* It tries each guess by a random walk that gives up early, until one survives. Then it resamples one
  column at a time to see which are errors (`Plan`).
* As a circuit this contradicts the assumption, unless a syndrome moves the test very little (`OneStep`).
* The paper's solver enlarges its batches of runs while a walk lasts. A circuit has no jumps, so we use
  several solvers instead, each with one size of batch (`Scales`).
* The hybrid argument adds the steps up, for the key and for the slots (`Hybrids`, `AllSteps`).

A theorem `HasSlotSolver w scales bits most δ floor` says that if the solver can afford
`baseline / (2^bits t²)` of the cheapest runs, for some `t ≤ most`, then all the steps together move a test by
about `δ t`, or by `2^(-floor/2)` if that is more (`Bounds`). The numbers in the proofs come from a search and
need no trust.

The solvers are tuned separately for one ciphertext and for many. Those named `large` are for large `t`, where
fewer spare rows suffice. This makes runs in batches cheaper, and the slot steps use the other rows to
eliminate columns, which makes the steps smaller.
-/
namespace ShannonKEM.KEM
open Solver

/-- A square-root bound for the key steps, with `w` spare bits in a block and the given scales. -/
abbrev QuantumLevel.HasKeySolver (L : QuantumLevel) (w : ℕ) (scales : List (ℕ × ℚ)) (bits : ℕ)
    (most δ : ℚ) (floor : ℕ) : Prop :=
  L.keyProblem.HasSquareRootBound (L.params.KeySteps L.keyProblem w scales) bits most δ floor

/-- The same for the slot steps. -/
abbrev QuantumLevel.HasSlotSolver (L : QuantumLevel) (w : ℕ) (scales : List (ℕ × ℚ)) (bits : ℕ)
    (most δ : ℚ) (floor : ℕ) : Prop :=
  L.slotProblem.HasSquareRootBound (L.params.SlotSteps L.slotProblem w scales) bits most δ floor

/-! ## ShannonKEM-1 -/

theorem key_large_level1 : quantumLevel1.HasKeySolver 120 [(15, 1), (0, 6.18)]
    214 11.5 0.00183 21 :=
  keySteps_of_check 96 120 ⟨15, 1.11, .single 6.28 0.0042⟩ 1.8e-4 117.2

theorem slots_large_level1 : quantumLevel1.HasSlotSolver 134 [(21, 1), (18, 2.03), (14, 16.9), (0, 316)]
    214 1.6 0.12 25 :=
  slotSteps_of_check 9 134 119 14079 85
    ⟨21, 1.06, .batch 18 2.04 3.1e-4 0.85 <| .batch 14 17 0.0044 1.6 <| .single 321 0.019⟩
    4.72e-4 13.1 407

theorem key_level1 : quantumLevel1.HasKeySolver 216 [(0, 1)]
    214 14.1 0.001347 118 :=
  keySteps_of_check 0 216 ⟨0, 1.0023, .single 1 0.048⟩ 2.22e-4 85.63

theorem slots_level1 : quantumLevel1.HasSlotSolver 215 [(21, 1), (18, 2.05), (14, 17.2), (0, 304)]
    214 0.816 0.1467 116 :=
  slotSteps_of_check 0 215 97 9408 151
    ⟨21, 1.093, .batch 18 2.06 6e-4 1.2 <| .batch 14 17.3 0.0049 1.7 <| .single 309 0.019⟩
    2.4e-4 60.9 498.9

theorem key_many_level1 : quantumLevel1Short.HasKeySolver 216 [(0, 1)]
    193 148 9.265e-7 131 :=
  keySteps_of_check 0 216 ⟨0, 1.000087, .single 1 0.0093⟩ 1.62e-6 84.95

theorem slots_many_large_level1 : quantumLevel1Short.HasSlotSolver 166 [(23, 1), (0, 3400)]
    193 3.13 6.519e-5 71 :=
  slotSteps_of_check 7 166 95 8975 86
    ⟨23, 1.0015, .batch 23 1 2.2e-5 1.7 <| .single 3460 0.0078⟩ 6.83e-7 4.66 298.9

theorem slots_many_level1 : quantumLevel1Short.HasSlotSolver 215 [(23, 1), (0, 3330)]
    193 3.16 7.271e-5 123 :=
  slotSteps_of_check 0 215 90 8099 149
    ⟨23, 1.0094, .batch 23 1 4.7e-5 0.98 <| .single 3390 0.0013⟩ 6.81e-7 11.6 337.5

/-! ## ShannonKEM-3 -/

theorem key_large_level3 : quantumLevel3.HasKeySolver 124 [(16, 1), (0, 15.3)]
    297 11.9 0.001917 22 :=
  keySteps_of_check 153 124 ⟨16, 1.15, .single 15.6 0.0054⟩ 1.32e-4 174.1

theorem slots_large_level3 : quantumLevel3.HasSlotSolver 132 [(24, 1), (20, 1.76), (16, 13), (0, 873)]
    297 1.58 0.1289 23 :=
  slotSteps_of_check 12 132 131 17016 79
    ⟨24, 1.082, .batch 20 1.77 1.2e-4 0.74 <| .batch 16 13.1 0.0022 2.3 <| .single 887 0.019⟩
    3.75e-4 16.4 543.5

theorem key_level3 : quantumLevel3.HasKeySolver 277 [(0, 1)]
    297 23 0.001269 176 :=
  keySteps_of_check 0 277 ⟨0, 1.0025, .single 1 0.05⟩ 2.56e-4 114.3

theorem slots_level3 : quantumLevel3.HasSlotSolver 276 [(24, 1), (20, 1.79), (16, 13.4), (0, 816)]
    297 0.814 0.1776 177 :=
  slotSteps_of_check 0 276 107 11448 155
    ⟨24, 1.19, .batch 20 1.8 4.5e-4 1.6 <| .batch 16 13.5 0.0028 2.6 <| .single 829 0.018⟩
    1.92e-4 117 753.1

theorem key_many_level3 : quantumLevel3.HasKeySolver 277 [(0, 1)]
    276 165 8.682e-7 176 :=
  keySteps_of_check 0 277 ⟨0, 1.000074, .single 1 0.0086⟩ 1.27e-6 113.3

theorem slots_many_large_level3 : quantumLevel3.HasSlotSolver 195 [(24, 1), (0, 2700)]
    276 3.2 5.233e-5 88 :=
  slotSteps_of_check 9 195 130 16818 88
    ⟨24, 1.0011, .batch 24 1 1.4e-5 1.9 <| .single 2750 0.0073⟩ 5.23e-7 4.42 320.2

theorem slots_many_level3 : quantumLevel3.HasSlotSolver 276 [(24, 1), (0, 2600)]
    276 3.26 5.908e-5 180 :=
  slotSteps_of_check 0 276 107 11448 155
    ⟨24, 1.0023, .batch 24 1 2e-5 2 <| .single 2650 0.0059⟩ 5.31e-7 7.69 362.9

/-! ## ShannonKEM-5 -/

theorem key_large_level5 : quantumLevel5.HasKeySolver 124 [(17, 1), (0, 37.4)]
    392 12.4 0.001695 21 :=
  keySteps_of_check 217 124 ⟨17, 1.2, .single 38 0.0067⟩ 9.45e-5 222.6

theorem slots_large_level5 : quantumLevel5.HasSlotSolver 168 [(24, 1), (20, 2.85), (16, 29.4), (0, 2000)]
    392 1.7 0.1238 13 :=
  slotSteps_of_check 15 115 133 17463 72
    ⟨24, 1.081, .batch 20 2.86 1.6e-4 1 <| .batch 16 29.5 0.0031 2.8 <| .single 2040 0.02⟩
    3.11e-4 19.2 677.8

theorem key_level5 : quantumLevel5.HasKeySolver 341 [(0, 1)]
    392 37.4 9.872e-4 239 :=
  keySteps_of_check 0 341 ⟨0, 1.0027, .single 1 0.052⟩ 2.87e-4 128.7

theorem slots_level5 : quantumLevel5.HasSlotSolver 340 [(24, 1), (20, 2.92), (16, 30.3), (0, 1840)]
    392 0.882 0.1775 244 :=
  slotSteps_of_check 0 340 113 12768 156
    ⟨24, 1.17, .batch 20 2.93 4.8e-4 1.9 <| .batch 16 30.4 0.0036 3 <| .single 1870 0.019⟩
    1.61e-4 179 974.2

theorem key_many_level5 : quantumLevel5.HasKeySolver 341 [(0, 1)]
    370 203 4.775e-7 239 :=
  keySteps_of_check 0 341 ⟨0, 1.000052, .single 1 0.0072⟩ 7.61e-7 127.5

theorem slots_many_large_level5 : quantumLevel5.HasSlotSolver 219 [(24, 1), (0, 3560)]
    370 3.43 3.115e-5 119 :=
  slotSteps_of_check 11 219 132 17302 82
    ⟨24, 1.00066, .batch 24 1 1e-5 1.7 <| .single 3620 0.0082⟩ 3.06e-7 4.3 349.5

theorem slots_many_level5 : quantumLevel5.HasSlotSolver 340 [(24, 1), (0, 3360)]
    370 3.53 3.613e-5 249 :=
  slotSteps_of_check 0 340 106 11235 154
    ⟨24, 1.0016, .batch 24 1 1.6e-5 1.7 <| .single 3420 0.0056⟩ 3.14e-7 7.31 406.3

end ShannonKEM.KEM
