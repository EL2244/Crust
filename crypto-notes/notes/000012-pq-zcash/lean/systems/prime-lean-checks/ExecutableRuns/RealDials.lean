import ExecutableRuns.WorldRun
/-! Runs at the real dials: short chains on both histories (E = 4,096), caps on actions and words, the cap on stamps. -/
open RunHarness PrimeDesign
def say (n : String) (a : IO String) : IO Unit := do let r ← a; IO.println s!"{n}: {r}"; (← IO.getStdout).flush
def tryIt (a : IO Unit) : IO String := try a; pure "taken" catch e => pure (toString e)
def junk (s : UInt64) (n : Nat) : Body := let w := fun i => toyH s (.prf, [num i])
  ⟨⟨[], [], [], 0, true, 0, sorted ((List.range n).map fun i => w (3 * i)), w (3 * n), []⟩, (List.range n).map fun i => (w (3 * i + 1), w (3 * i + 2)), 1, w (3 * n + 1)⟩
def short {Hi : Hist} (nm : String) (s : Sim Hi) : IO Unit := do
  s.skipTo s.c.hold; let k ← s.cast; let E := 2 ^ s.c.lgE; let as ← [300, 200].mapM (s.own k.A ·); let ci ← s.coin k.a 505
  s.mine [← s.pay [{ G := ← s.grp k.A (as ++ [← s.own k.A 5 .fee]) [ci], seeds := [k.a] }] 4 (← s.tip) (tin := [ci]), ← s.actionFree k (← s.tip)]
  s.mine [(← s.simple k.a as[0]!.o k.B 100 (← s.tip)).1]; s.skipTo (2 * E + 511)
  s.mine [(← s.simple k.a as[1]!.o k.B 100 (← s.tip) 2).1]
  let (l, t) ← s.check [k.a, k.b] [k.A, k.B]; IO.println s!"{nm}: failed {(l.filter (!·.2)).map (·.1)} of {l.length}; {t}"
def caps (E : Env) : IO Unit := do
  let c := { Cfg.real with lgE := 1, hold := 0 }; let (s, st) ← simBuilder E c; let k ← s.cast
  let put := fun (b : Body) => do s.mineTx false (s.txsOf ⟨(b, []), ⟨0, (← s.tip).2, []⟩, []⟩)
  say "4,096 actions" (tryIt (put (junk 1 4096)))
  let o ← s.to k.A 50; let p ← s.pay [{ G := ← s.grp k.K [o, ← s.to k.K 0 .fee], seeds := [k.hk], dev := false }] 0 (← s.tip) (tin := [← s.coin k.hk 50])
  say "4,095 actions, 8,191 words" (tryIt (put (junk 1 4095))); s.mine [p]; s.mine []
  for d in [0, 1] do
    st.modify fun x => { x with minD := d, ixd := {} }; let n := (← s.dag.get).size
    say s!"old note through 8,194 words, least depth {d}" (tryIt do let back ← s.save; let q ← s.simple k.a o.o k.B 9 (← s.tip) 1; s.mineTx true (s.txsOf q.1)
                                                                    IO.println s!" nodes {(← s.dag.get).size - n}, banks {((← st.get).ixd.toList.map (·.2.bks.length))}"; back)
def many (E : Env) : IO Unit := do
  let s ← simFile E .real; let a := (← s.svc.tip).2
  s.skipTo 9; say "block 9, in the hold" (tryIt (s.mineTx false (s.txsOf ⟨(junk 1 0, []), ⟨0, a, []⟩, []⟩))); s.skipTo 10
  for n in [255, 254] do say s!"{n} stamps" (tryIt (s.mineTx false ((List.range n).flatMap fun i => s.txsOf ⟨(junk (.ofNat i) 0, []), ⟨0, a, []⟩, []⟩)))
-- arguments: any of builder, caps, file, many
def main (a : List String) : IO Unit := do
  if a.contains "builder" then short "builder, real dials" (← simBuilder envB3 .real).1
  if a.contains "caps" then caps envB3
  if a.contains "file" then short "file, real dials" (← simFile envB3 .real)
  if a.contains "many" then many envB3
