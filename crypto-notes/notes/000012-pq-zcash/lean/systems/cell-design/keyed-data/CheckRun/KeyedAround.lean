import CheckRun.Around
import CellSpec.CellSoundness
import CellSpec.KeyedAbsence
/-! KeyedAround DIR NAME..: writes NAME.kept for cells and the clearing step in a folder of circuits exported in the keyed-data mode. For the clearing step, these are the rows that its checker reads. -/
open TowerField RowChecker Leaf CircuitFile
unsafe def main (a : List String) : IO Unit := do
  let d := a.head!; let sig ← load file s!"{d}/signature"
  for n in a.tail do
    let f ← load file s!"{d}/{n}"; let p := f.params
    let clearing := fun R find => (·.2) <$> KeyedTrie.check (par 0 0 0 0 #[]) f.o f.zb f.cap R f.fresh find p[0]! p[1]!
    let k ← around f (gadget sig) fun Γ R find => if n = "clearing" then clearing R find else (·.2) <$> Cell.check (par p[0]! p[1]! p[2]! p[3]! #[]) f.o f.zb f.cap R f.fresh find Γ
    let k ← if n = "clearing" then (fun s => { k with fresh := k.fresh.take s.i, marks := #[] }) <$> IO.ofExcept (clearing (tableK k.g) (finder (index (tableK k.g)))) else pure k
    IO.FS.writeBinFile s!"{d}/{n}.kept" k.bytes
