import tools.Parts
/-! ExportParts DIR [ID..]: writes DIR/p.ID, the parts of each circuit as op lists, and DIR/n.11, the number of the rule behind each term of the link that must vanish (0 for the lift). -/
open Tools CompiledCircuits.PaymentCircuits
def main (a : List String) : IO Unit := do
  let l := (LedgerRules.RecursiveRows.RecursiveSoundness.huR testCfg.P testCfg.d 4 Shp.one CompiledCircuits.BlakeRowVerifier.cidH).names
  IO.FS.writeBinFile s!"{a.head!}/n.11" (puts .empty (l.map fun | .slot i => i | _ => 0))
  for i in (if a.length > 1 then a.tail.map String.toNat! else ids) do
    let l := parts testCfg i
    for p in l do
      if p.ports.length ≠ p.stm.port.length then throw (IO.userError s!"id {i} part {p.name}: {p.stm.port.length} ports")
    let b := putParts l
    IO.FS.writeBinFile s!"{a.head!}/p.{i}" b
    IO.println s!"id {i}: {l.map (·.name)}, {b.size} bytes"
