import Lean
import RecursiveGate.RegistryTestEnd
import RecursiveGate.PoolCheck
import UnpinnedLevels.CubeRootLevels
/-! Prints which coding lemmas the proof of each listed theorem uses: the count at the Johnson radius ("certified count"), the polynomial-multiplier test ("seed lemma") and the cube-root bound ("cube-root lemma"). -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv; let mut seen : Std.HashMap Name Nat := {}
  let lib := env.header.moduleNames.map fun m => [`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop].contains m.getRoot
  for r in [``TowerProofs.HiddenFolds.mca_hcChild, ``TowerProofs.AgreeCount.mca_hcs, ``RecursiveVerifier.Shw.knowU, ``RecursiveVerifier.Shw.TbU.one, ``CompiledCircuits.HiddenChild.child_know, ``CompiledCircuits.HiddenChild.know_sound, ``CompiledCircuits.ServiceTables.child_know, ``CompiledCircuits.ServiceTables.know_sound, ``CompiledCircuits.Cfg.rec_chainP, ``RecursiveVerifier.Shp.knowU, ``RecursiveVerifier.Shw.know_rows, ``RecursiveGate.Gt.good] do
    let mut st := #[(r, (none : Option (Array Name)))]
    while !st.isEmpty do
      let (y, d) := st.back!; st := st.pop
      if let some u := d then seen := seen.insert y (u.foldl (fun a z => a ||| seen.getD z 0) (seen.getD y 0))
      else if !seen.contains y then
        seen := seen.insert y (if y == ``CorrAgreeCount.bad_count then 1 else if y == ``RecursiveVerifier.Pn.pin then 2 else if y == ``Cube.cube then 4 else 0)
        if !((env.getModuleIdxFor? y).map (lib[·.toNat]!)).getD false then if let some i := env.find? y then let u := i.getUsedConstantsAsSet.toArray; st := st.push (y, some u) ++ u.map (·, none)
    let f := seen.getD r 0
    IO.println s!"{r}: certified count {f.testBit 0}, seed lemma {f.testBit 1}, cube-root lemma {f.testBit 2}"
