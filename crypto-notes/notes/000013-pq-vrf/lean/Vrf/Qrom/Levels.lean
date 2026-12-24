import Vrf.Qrom.Proof.Normal.Levels
/-! # The normal form: pins of its wrappers, counts of its smaller reductions, and its bounds in plain numbers -/
namespace Vrf.Qrom.Normal
theorem wrappers : Verifies ∧ Classes ∧ Terms ∧ Guessed ∧ Logs ∧ Shows ∧ Passes :=
  ⟨verifies, classes, terms, guessed, logs, shows, passes⟩
theorem smallCounts : Lists ∧ GuesserCalls ∧ TestCalls ∧ TesterCalls ∧ OutsideLifts := ⟨lists, guesserCalls, testCalls, testerCalls, outsideLifts⟩
theorem levels : Levels.Outer ∧ Levels.Split ∧ Levels.Schemes ∧ Levels.Predicted ∧ Levels.Games ∧ Levels.Inner ∧ Cubic ∧ Levels.Bias ∧
    Levels.Shot ∧ Levels.Cipher :=
  ⟨Levels.outer, Levels.split, Levels.schemes, Levels.predicted, Levels.games, Levels.inner, cubic, Levels.bias, Levels.shot, Levels.cipher⟩
end Vrf.Qrom.Normal
