import EKEX.Statements
import EKEX.Sessions.Correctness
import EKEX.Sessions.Security

/-! # The theorems about sessions of eKEX, from four facts about one batch

`Sessions/Correctness.lean` and `Sessions/Security.lean` explain the two arguments, for any protocol. -/

noncomputable section
namespace EKEX
open Complexity
set_option exponentiation.threshold 300

/-- A batch is short and is usually accepted, and under the assumption Bob's string is hard to detect and hard to guess. -/
structure Protocol.SoundBatch (P : Protocol) : Prop where
  short : len P.Messages ≤ 2 ^ 60
  fails : (P.batch.pr fun B => ¬P.Accepts B) ≤ 0.0038
  undetected : ∀ G, Assumption G → ∀ T : ℝ, 2 ^ 43 ≤ T → T ≤ 2 ^ 128 →
    P.HardToDetect (observers G) (40 * T + 2 ^ 92) (2 ^ 17 * T + 2 ^ 135) (20 * (T / 2 ^ 10) ^ 2) (1 / 2 ^ 273) (T / 2 ^ 169)
  unguessed : ∀ G, Assumption G → ∀ T : ℝ, 2 ^ 43 ≤ T → T ≤ 2 ^ 143 →
    P.HardToGuess (observers G) 280 (2.15 * T + 2 ^ 92) (2400 * T + 2 ^ 135) (T / 2 ^ 10) (0.98 * T / 2 ^ 175)

theorem eKEX_runs (swap : Bool) : (eKEX.protocol swap).runs ≤ 696 := (by decide : 304 * 2 ≤ 696)

variable (sound : ∀ swap, (eKEX.protocol swap).SoundBatch)
include sound

theorem correctness_of_sound : Correctness := fun swap I admissible =>
  ⟨(I.pr_abort (eKEX_runs swap) admissible (sound swap).fails).trans_le (by norm_num), I.pr_inconsistent (eKEX_runs swap)⟩

theorem quantumSecurity_of_sound : QuantumSecurity := fun G hard swap I admissible _ few =>
  quantum_security_of_hard (eKEX_runs swap) (sound swap).short ((sound swap).fails.trans (by norm_num)) I admissible few
    ((sound swap).undetected G hard)

theorem classicalSecurity_of_sound : ClassicalSecurity := fun G hard swap I admissible _ few =>
  classical_security_of_hard (eKEX_runs swap) (sound swap).short ((sound swap).fails.trans (by norm_num)) I admissible few
    ((sound swap).unguessed G hard)

end EKEX
