import tools.Checks
import RecursiveGate.FirstHiddenChildren
/-! CheckFirst DIR: runs fstOk, the check that firstH assumes beside recOk and svOk, on the circuit files of the 81 kB variant.
    As a control it runs the same check with the files of pay and hv exchanged. -/
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open Tools RecursiveGate
def main (args : List String) : IO UInt32 := do
  let (c, S) ← setting args.head!; let x ← load (c := c) args.head!
  let r := fstOk c x.z x.sv
  let s := fstOk c { x.z with b := fun i => x.z.b (if i = 5 then 3 else if i = 3 then 5 else i) } x.sv
  IO.println s!"first challenge at steps {nC c} and {nS c}"
  IO.println s!"fstOk {r}"; IO.println s!"fstOk with two files exchanged {s}"
  pure (if r && !s then 0 else 1)
