import RecursiveGate.ParallelTest
import LedgerRules.PinNumbers
import tools.PartFile
/-! The release relation and the signature checks, for the AES proof signature with several seats. This file replaces the one of the same name in systems/recursive-machine-checks. -/
namespace Tools
open CompiledCircuits CompiledCircuits.DerivationTables LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness List
/-- DIR/seats is a line: fast or short, the seats of a check in null, sgx and rl, and the checks in null -/
def signer (dir : String) (c : CompiledCircuits.Cfg) (S : Shp) : IO Shp := do
  let x := ((← IO.FS.readFile s!"{dir}/seats").trimAscii.toString.splitOn " ").toArray; let n := fun i => x[i]!.toNat!
  pure (sig (if x[0]! = "fast" then VerifierRows.fast else VerifierRows.short) c.chid { S with g := fun i => if i = 8 then n 1 else if i = 9 then n 2 else n 3, cp := n 4 })
variable [S : Shp] (c : CompiledCircuits.Cfg)
def release : Stm := (Many.rlR c.P c.d (S.g 11) 1 S.one).stm c.cv
/-- seat n shows its word under the names 1100 + 4 n, .., and its key and message under 1400 + 8 n, .. -/
def sigs (i : Nat) : List Part := let n := (os c i).length; let g := S.g i
  (range n).map (fun j => rel s!"row{j}" (Many.seatR.stm c.cv) (names (1100 + 4 * j) 4 ++ names (1400 + 8 * j) 8)) ++ (range (n / g)).map fun k => rel s!"sig{k}" (S.G g) (names (1400 + 8 * g * k) (8 * g))
end Tools
