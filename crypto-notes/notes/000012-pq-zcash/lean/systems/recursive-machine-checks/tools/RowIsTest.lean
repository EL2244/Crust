import tools.ChainRun
import PlainWords.BranchTable
/-! The row on which the chain is run is that of mixAll_test. -/
example (key) : Tools.ChainRun.row Tools.testCfg key = PlainRecursion.testRow (Tools.ChainRun.row Tools.testCfg key) key := rfl
