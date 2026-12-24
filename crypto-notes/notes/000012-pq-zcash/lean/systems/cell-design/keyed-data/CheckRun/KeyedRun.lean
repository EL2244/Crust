import CheckRun.Shapes
import CellSpec.CellSoundness
import CellSpec.KeyedMerge
/-! Runs the checkers of the keyed-data mode on exported circuits. Arguments: the file of the signature check, then files named cell, clearing, merge or update. -/
open TowerField RowChecker Leaf CircuitFile

def checkFile (sig : File) (name : String) (f : File) : Except String String := do
  if name.startsWith "merge" then return ← mergeFile (Recursion.keyedDataG (par 0 0 0 0 #[]) f.params[6]!) true f
  let p := f.params; let R := tableK f.g; let m := index R; let find := finder m
  if name.startsWith "cell" then
    let (_, s) ← Cell.check (par p[0]! p[1]! p[2]! p[3]! #[]) f.o f.zb f.cap R f.fresh find (gadget sig)
    pure s!"{s.nh - f.zb - 1} hash calls, {f.rows} constraints, {coverage R find s.used}"
  else if name.startsWith "update" then
    let (c, d, per, k, r, ni, id, nz, tb, len) := (p[0]!, p[1]!, p[2]!, p[3]!, p[4]!, p[5]!, p[6]!, p[7]!, p[8]!, p[9]!)
    let jump s nh := if s = k * r then f.zb + 1 else if s % r = 0 then tb + s / r * len else nh
    let ix it q := (it % (k / per) * per + q) * r + it / (k / per)
    let (_, s) ← ClearedLeafRows.SharedGadgets.Keyed.checkN (par 0 0 0 0 #[]) f.o f.zb f.cap R f.fresh find c d per (k * r) ni jump ix
      (fun it => 256 * (f.zb + 2 * (it + 1)) + 184) (if ni = 1 then 0 else (ni - 1).log2 + 1) id nz ((p.extract 10).toList.map (.ofNat 64))
    pure s!"{ni} items of {2 * per} keys to depth {d}, {f.rows} constraints, {coverage R find s.used}"
  else
    let (_, s) ← KeyedTrie.check (par 0 0 0 0 #[]) f.o f.zb f.cap R f.fresh find p[0]! p[1]!
    pure s!"{s.nh - p[1]!} hash calls, {coverage R find s.used} in one slot"

def main : List String → IO Unit
  | sig :: l => do let s ← load file sig; l.forM fun path => do report path (checkFile s (stem path) (← load file path))
  | [] => pure ()
