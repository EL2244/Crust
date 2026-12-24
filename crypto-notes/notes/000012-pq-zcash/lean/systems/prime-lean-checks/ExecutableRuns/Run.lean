import ExecutableRuns.WorldRun
open RunHarness PrimeDesign
def go {Hi : Hist} (nm : String) (s : Sim Hi) (hw : Hi.Wt → Nat) : IO Unit := do
  let k ← s.cast; let _ ← s.honest k
  let (l, t) ← s.check [k.a, k.b, k.c, k.q1, k.q2, k.q3] [k.A, k.B, k.C, k.Q]
  IO.println s!"{nm}: {if l.all (·.2) then "ALL HOLD" else "FAILS"} {l.length} clauses; failed {(l.filter (!·.2)).map (·.1)}\n  {t}"
  let D ← s.dag.get; let O ← s.obs.get; let ty := fun (i : Option Nat) => ((i.bind (O[·]?)).map (·.ctorIdx + 1)).getD 0
  IO.println s!"  steps {census 37 (D.toList.map (·.1.ctorIdx))}"
  IO.println s!"  hist witnesses {census 21 (D.toList.filterMap fun n => match n.1 with
    | .hist w | .clearOpen w _ | .clearExtend w _ | .liveOpen w _ | .oldOpen w | .own w _ | .lift w => some (hw w) | _ => none)}"
  IO.println s!"  rows (step, left type, right type) {((D.toList.filter (·.1.ctorIdx ≠ 0)).map fun n => (n.1.ctorIdx, ty n.2.1, ty n.2.2)).eraseDups.length}"
-- arguments: builder, file or both; optional b3 or a seed, exact, deep
def main (a : List String) : IO Unit := do
  let E := if a.contains "b3" then envB3 else envToy (.ofNat ((a.filterMap (·.toNat?)).headD 0))
  let c := { Cfg.toy with X := a.contains "exact", lv := if a.contains "deep" then 2 else 1 }
  if a.contains "builder" then go "builder" (← simBuilder E c).1 BuilderHist.Wt.ctorIdx
  if a.contains "file" then go "file" (← simFile E c) FileHist.Wt.ctorIdx
