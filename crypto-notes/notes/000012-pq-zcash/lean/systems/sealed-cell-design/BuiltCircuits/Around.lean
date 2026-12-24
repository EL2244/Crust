import BuiltCircuits.Parameters
import CheckRun.Around
/-! AroundAuthority SIGNATURE FILE..: writes FILE.kept for exported circuits Au0, A4, A8 and A16: the rows around the copies of the signature check. -/
open TowerField RowChecker Leaf CircuitFile SealedCell.Check
unsafe def main : List String → IO Unit
  | sig :: l => do
    let Γ := gadget (← load file sig)
    for n in l do
      let f ← load file n; let p := f.params.toList
      let k ← around f Γ fun Γ R find => let i := Built.input f.o f.cap p f.marks.toList f.g f.fresh find
        if p[0]! = 1 then (·.2) <$> checkAu0 (Built.par p) Γ (Built.entry p) i R else (·.2) <$> checkFlat (Built.par p) Γ (Built.entry p) i R true p[1]! 4
      IO.FS.writeBinFile s!"{n}.kept" k.bytes
  | [] => pure ()
