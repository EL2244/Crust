import RecursiveGate.ParallelTest
import tools.PartFile
/-! What depends on the signer: the release relation and the signature checks of null, sgx and rl. A folder with another signer replaces this file and PoolAdvice.lean. -/
namespace Tools
open CompiledCircuits CompiledCircuits.DerivationTables LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness List
/-- the numbers of the signer, read from the folder of the files; the hash-based signer has none -/
def signer (_dir : String) (_c : CompiledCircuits.Cfg) (S : Shp) : IO Shp := pure S
variable [S : Shp] (c : CompiledCircuits.Cfg)
def release : Stm := (rlR c.P c.d 1 S.one).stm c.cv
/-- the words of seat n have the names 1100 + 4 n, .. -/
def sigs (i : Nat) : List Part := (range (os c i).length).flatMap fun n => let q := names (1200 + 8 * n) 8
  [rel s!"row{n}" ((rowR.moved free false).stm c.cv) (names (1100 + 4 * n) 4 ++ q), rel s!"sig{n}" c.G q]
end Tools
