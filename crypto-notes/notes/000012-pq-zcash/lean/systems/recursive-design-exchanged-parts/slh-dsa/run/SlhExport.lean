import tools.Parts
import tools.Setting
import SlhRegistry.RegistryTests
/-! SlhExport DIR: writes DIR/p.ID for the registry with SLH-DSA. Only null, sgx and rl differ from the hash-signer registry: the root of a child fw stands in for each signature check. -/
open Tools CompiledCircuits LedgerRules.RecursiveRows.RecursiveSoundness
def slhParts [S : DerivationTables.Shp] (c : CompiledCircuits.Cfg) (i : Nat) : List Tools.Part :=
  if i = 11 then [rel "app" ((RowPred.rlR c.P c.d 1 S.one).stm c.cv) (names 0 8 ++ names 14 4)]
  else if i = 8 ∨ i = 9 then [rel "app" ((RowPred.gR c.d 1 (i = 9) (SlhRegistry.os c i)).stm c.cv) (names 0 8 ++ names 14 4)] else if i = 13 ∨ i = 14 then [] else parts c i
def main (a : List String) : IO Unit := do
  let (c, S) ← setting a.head!
  IO.FS.writeBinFile s!"{a.head!}/tag1032" (puts .empty ((LedgerRules.BackendDecider.ws4 (LedgerRules.ChainCircuits.tagCv c.nt c.chid 1032)).toList.map (·.toNat)))
  for i in SlhRegistry.ids do IO.FS.writeBinFile s!"{a.head!}/p.{i}" (putParts (slhParts (S := S) c i))
