import tools.Node
import LedgerRules.Witnesses
/-! The parameters of Check and Node, and Node's record of the branch, are those of `uTab_test`. The records differ only in the memo formats, which checkRow does not read. -/
open LedgerRules.ChainCircuits CompiledCircuits.Cfg
example : Tools.testCfg = testNet := rfl
example {σ τ ρ : Type} (a : Ln3 σ τ ρ) (p X Hs) : checkRow Hs (Tools.Node.row p) = checkRow Hs (brAt (testRow a p) [] (testEx X) 0) := rfl
