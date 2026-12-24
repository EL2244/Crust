import tools.Seats
import tools.Advice
/-! The parameters of a run. Without a file DIR/setting they are the test parameters and the shapes of the 81 kB variant.
    The file has the ledger's parameter L; the sizes mw, one, lh, lv, lb, kw, kc, sn, sd; and the words of the shapes Pool, Seal, Big and Mid. -/
namespace Tools
open CompiledCircuits CompiledCircuits.DerivationTables
def testCfg (L : Nat := 0) : CompiledCircuits.Cfg := ⟨1, 4, 12, L, 511, 25, 65536, 32, 4095, 0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 16384, 13, 8, 1, 16, 4, 3⟩
def setting (dir : String) : IO (CompiledCircuits.Cfg × Shp) := do
  let p := s!"{dir}/setting"; if !(← System.FilePath.pathExists p) then return (testCfg, ← signer dir testCfg shpBuilt)
  let (x, s) := (((do pure (← many word, ← many (many word)) : Rd _).run (← IO.FS.readBinFile p)).run 0).1
  let sh := fun i => s[if i = 65 then 1 else if i = 18 then 3 else if wide i then 2 else 0]!; let cap := (Array.range 66).map fun i => RecursiveGate.capE (sh i) - RecursiveGate.zbE (sh i)
  let nc := (sh 5)[0]!; let np := max nc (sh 16)[0]!; let hc := 67 + 6 * nc; let hp := 73 + 6 * np
  if h : (16 < hc ∧ 16 < hp) ∧ cap.getD 1 0 = cap.getD 5 0 ∧ x[5]! < 2 ^ 20 ∧ (x[6]! ≤ 98 ∧ x[7]! ≤ 98) ∧ 0 < x[7]! ∧ 0 < x[8]! then
    pure (testCfg x[0]!, ← signer dir (testCfg x[0]!) { shpBuilt with
      shape := sh, cap := (cap.getD · 0), hc, hp, nc, np, mw := x[1]!, one := x[2]!, lh := x[3]!, lv := x[4]!, lb := x[5]!, kw := x[6]!, kc := x[7]!, sn := x[8]!, sd := x[9]!, ok := h })
  else throw (IO.userError "sizes out of range")
end Tools
