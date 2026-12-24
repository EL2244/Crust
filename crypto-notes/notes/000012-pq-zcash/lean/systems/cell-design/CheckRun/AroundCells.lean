import CheckRun.Around
import CellSpec.CellWithSignature
import CellSpec.AbsenceNode
/-! AroundCells DIR [NAME..]: writes signature.kept and NAME.kept for cells and the clearing step in a folder of exported circuits. For the signature check and the clearing step, these are the rows that their checkers read. -/
open TowerField RowChecker Leaf CircuitFile PreimageSigRows
def hashRows (f : File) : Except String File := do
  let Γ := gadget f; let R := tab Γ; let find := finder (index R); let fresh (n : Nat) := 2 ^ 25 + n
  let isBit n := let v := var (fresh n); find (mulR v v v) < R.size
  let nonces := (List.range' 4 34).map fun n => ((List.range Γ.nw).find? fun i => find ⟨[], var (256 * (lst n + 1) + 166) ++ var (fresh i)⟩ < R.size).getD 0
  let some B := (List.range Γ.nw).find? fun b => (List.range' b 144).all isBit | throw "no run of 144 bits"
  let cols := ((nonces ++ List.range' B 144).map fresh).toArray
  let s ← check (par 0 0 0 0 #[]) B Γ R cols find
  let l := (Γ.rows.zipIdx.filter fun x => s.used[x.2]!).map (·.1)
  if l.any (1 < ·.ps.length) then throw "a sum of products"
  pure ⟨0, 0, 0, #[B], ⟨l.filterMap fun r => r.ps.head?.map fun p => (p.1, p.2, r.c), (l.filter (·.ps = [])).map (·.c), []⟩, #[Γ.nh, Γ.na, Γ.nw], cols, #[]⟩
unsafe def main (a : List String) : IO Unit := do
  let d := a.head!; let sig ← load file s!"{d}/signature"
  IO.FS.writeBinFile s!"{d}/signature.kept" (← IO.ofExcept (hashRows sig)).bytes
  for n in a.tail do
    let f ← load file s!"{d}/{n}"; let p := f.params
    let clearing := fun R find => (·.2) <$> ClearedLeafRows.checkX (par 0 0 0 0 #[]) f.o f.zb f.cap R f.fresh find p[0]! p[1]!
    let k ← around f (gadget sig) fun Γ R find => if n = "clearing" then clearing R find else (·.2) <$> Cell.check (par p[0]! p[1]! p[2]! p[3]! (p.extract 4)) f.o f.zb f.cap R f.fresh find Γ
    let k ← if n = "clearing" then (fun s => { k with fresh := k.fresh.take s.i, marks := #[] }) <$> IO.ofExcept (clearing (tableK k.g) (finder (index (tableK k.g)))) else pure k
    IO.FS.writeBinFile s!"{d}/{n}.kept" k.bytes
