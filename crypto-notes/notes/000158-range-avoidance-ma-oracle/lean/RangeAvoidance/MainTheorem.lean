import RangeAvoidance.Statements
import RangeAvoidance.Algorithm
import RangeAvoidance.Oracles.Compile

/-!
# Theorem 1.1, with and without an oracle

The algorithm works for any function that can be evaluated, and a circuit can be evaluated.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

theorem inFP_missing : InFP prMA fun G : Instance => missing G.2.run := by
  have circuit : Evaluates enc (fun (G : Instance) (_ : Unit) => G.2.run) (.to ∅) :=
    ⟨by ptime, by ptime, .of_ptime (by ptime)⟩
  exact prMAWith_empty ▸ (computes_missing circuit).inFP

/-- **Theorem 1.1.** -/
theorem main_theorem : MainTheorem := ⟨fun G => missing G.2.run, fun _ => misses_missing _, inFP_missing⟩

/-- **Remark 8.18.** -/
theorem relativizes : Relativizes :=
  ⟨fun _ => missing, fun _ => misses_missing, inFP_missing, fun A => (computes_missing (evaluates_oracleCircuit fun _ => A)).inFP⟩

/-- **Remark 8.18, for all oracles at once.** -/
theorem one_machine : OneMachine :=
  ⟨fun _ => missing, fun _ => misses_missing, (computes_missing (evaluates_oracleCircuit fun A => A)).exists_machine⟩

end RangeAvoidance
