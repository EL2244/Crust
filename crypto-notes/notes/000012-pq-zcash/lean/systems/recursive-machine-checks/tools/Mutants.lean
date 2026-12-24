import tools.Checks
/-! Mutants DIR N: plants faults in the registry of the 81 kB variant, keeps the advice, and runs the parts of recAll and svOk that read the changed data.
The comparison with the registry key is left out, since any change would fail it. N constraints are removed from each circuit, one at a time. -/
open CompiledCircuits CompiledCircuits.DerivationTables LedgerRules.BackendDecider RecursiveGate Tools
/-- The matrices that hold a constraint of each kind: products, linear, sums of products. -/
def kinds : List (List Nat) := [[0, 1, 2], [3], 8 :: List.range' 16 16]
/-- The file b without the entries of row r in the matrices qs. -/
def blank (b : ByteArray) (qs : List Nat) (r : Nat) : ByteArray := Id.run do
  let O := offs b; let mut o := b.extract 0 64
  for q in [0:64] do
    let p := O[q]!; let n := wd b p
    if q ∈ qs ∧ r < n then
      let lo := if r = 0 then 0 else wd b (p + 1 + r); let d := wd b (p + 2 + r) - lo; let e := p + 2 + n
      o := puts o [n, wd b (p + 1) - d]
      for i in [0:n] do o := put o (wd b (p + 2 + i) - if r ≤ i then d else 0)
      o := o ++ b.extract (8 * e) (8 * (e + 4 * lo)) ++ b.extract (8 * (e + 4 * (lo + d))) (8 * O[q + 1]!)
    else o := o ++ b.extract (8 * p) (8 * O[q + 1]!)
  return o
/-- The parts that read the file of circuit i. -/
def parts (x : Files) (i : Nat) (b : ByteArray) : List (String × Bool) := let c := testCfg
  let z := { x.z with b := fun j => if j = i then b else x.z.b j }; let g := gtH c z x.ct x.a x.key
  [("fileOk", fileOk g.k (wW g.k) (sp z.b i)), ("oneOk", oneOk c z.b z.d (cacOk c z.b z.d.f z.e) i), ("nodeOk", g.one g.R i), ("svOk", i ≠ 3 || svOk c z x.sv)]
def failed (l : List (String × Bool)) : List String := (l.filter (!·.2)).map (·.1)
def blocks (k : ByteArray) : Bool := blkF k && blkEq k && CarryBlocks.wideEq k && CarryBlocks.wideLt k
def main (a : List String) : IO Unit := do
  let x ← load testCfg a[0]!; let n := a[1]!.toNat!; let mut g := mkStdGen 1
  IO.println "proof parameters: one query or one bit of grinding fewer at one level"
  for i in [5, 65, 16, 18] do
    let e := shape i; let l := (List.range e[7]!).flatMap fun j => [10 + 4 * j, 11 + 4 * j]
    IO.println s!"  shape of id {i}: passes {shB e}; refused {l.countP fun p => !shB (e.modify p (· - 1))} of {l.length}"
  IO.println s!"bit matrices: pass {blocks x.z.k}; one entry moved to the next column"
  for q in [0:6] do
    let o := (ko x.z.k)[q]!; let mut bad := 0
    for _ in [0:10] do
      let (j, h) := randNat g 0 (kw x.z.k (o + 16384) - 1); g := h; let p := 8 * (o + 16385 + j)
      if !blocks (x.z.k.set! p (x.z.k[p]! ^^^ 1)) then bad := bad + 1
    IO.println s!"  matrix {q}: refused {bad} of 10"
  IO.println "circuits: one constraint removed"
  let mut all := (0, 0)
  for i in ids do
    let b := x.z.b i; let O := offs b; let mut jobs := []
    let rows := fun (s k : Nat) => (kinds[k]!.map fun q => wd b O[s + q]!).foldl max 0
    let places := [0, 32].flatMap fun s => [0, 1, 2].map fun k => (s, k, rows s k); let total := (places.map (·.2.2)).sum
    while jobs.length < n do
      let (j, h) := randNat g 0 (total - 1); g := h
      let (s, k, r) := (places.foldl (fun (y : Nat × Option (Nat × Nat × Nat)) p => if y.2.isSome then y else if y.1 < p.2.2 then (0, some (p.1, p.2.1, y.1)) else (y.1 - p.2.2, none)) (j, none)).2.get!
      let m := blank b (kinds[k]!.map (s + ·)) r
      if m.size < b.size then jobs := ((s, k, r), Task.spawn fun _ => failed (parts x i m)) :: jobs
    let l := jobs.map fun y => (y.1, y.2.get); let bad := l.countP (·.2 ≠ []); all := (all.1 + bad, all.2 + n)
    let by_ := ["fileOk", "oneOk", "nodeOk", "svOk"].map fun s => s!"{s} {l.countP (s ∈ ·.2)}"
    IO.println s!"  id {i}: unchanged file fails {failed (parts x i b)}; refused {bad} of {n}, by {by_}; passed (list, kind, row) {(l.filter (·.2 = [])).map (·.1)}"
    (← IO.getStdout).flush
  IO.println s!"refused {all.1} of {all.2}"
