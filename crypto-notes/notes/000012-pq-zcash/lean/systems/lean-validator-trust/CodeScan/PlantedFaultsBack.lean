import CodeScan.CodeScan
import CodeScan.PlantedFaults
open Lean Elab Command ByteValidator.ScanKit.Scan
run_cmd do
  let env ← getEnv
  let s := closure env [``ByteValidator.ScanKit.Plant.all]
  IO.println s!"{(s.toList.filter (ours env)).filterMap fun n => let f := flags env n; if f.isEmpty then none else some (n, f)}"
  IO.println s!"twin c {← liftTermElabM (twin ``ByteValidator.ScanKit.Plant.c)}, perm {s.contains ``ByteValidator.perm}, first-order {← liftTermElabM (firstOrder (mkConst ``ByteValidator.ScanKit.Plant.S) (← IO.mkRef {}))}"
