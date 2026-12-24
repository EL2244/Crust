import tools.InputAdvice
import tools.ReadPlan
import RecursiveGate.StoredTableRows
/-! RunInputs DIR: runs the checks that Family.ok and input_public name, on the folder of RunCheck. It tests them on changed copies,
reads a planted constant from DIR/tau if there is one, and compares the table of an input with the prototype's, for the steps DIR/table.ID and DIR/child.ID.J. -/
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open CompiledCircuits TowerField RecursiveGate GenericNodeText StepInputs Tools
open NodeHiding.Files (look tab Plan okFile)
open RecursiveVerifier.NodeText (vk omK)
def values (ρ : Env) (p : Array Op) : Array (List K) := p.foldl (fun V o => let x := match o with
  | .app o a => sem ρ o (a.map fun r => (V.getD r []).getD 0 0) | .out j r => [(V.getD r []).getD j 0]; V.push x) #[]
/-- The input of the step with table w: is it valid, and on how many of the words that the program leaves alone do w and the input's table differ? -/
def compare (g : Gt) (i : Nat) (P : Plan) (ap : List ((Stm × List Nat) × Prog × Lay)) (a : Advice) (kids : List Object) (w : Nat → K) : String := Id.run do
  let env := fun (f : Nat → K) => (⟨f, cF, fun _ _ => []⟩ : Env); let data := fun n v => ev w ((ap.getD n ((⟨[], [], []⟩, []), noAd)).2.2.var v)
  let V := ap.zipIdx.map fun (y, n) => values (env (data n)) y.2.1.ops; let v0 := fun (V : Array (List K)) r => (V.getD r []).getD 0 0
  let ports := (ap.zip V).flatMap fun (y, V) => y.1.2.zip (y.2.1.port.map (v0 V ·.1)); let link := Std.HashMap.ofList ports; let ad := columns g i
  let x : Input := ⟨kids, dg (P.root.map w) 0, dg ((List.range 4).map fun j => ev w (ad.var (300 + j))) 0, w P.br = 1, ⟨0, 0, 0, 0⟩, (link.getD · 0), data⟩
  let x := { x with td := dg ((List.range 4).map fun j => ev w (ad.var (308 + j))) 0 }
  let checks := ((g.kids i).zip kids).all fun (p, o) => o.id ∈ p && RootCheck.Vf (xof realC) g.R (fun j _ => verifier g j) o.id (g.X.lo o.id) (o.digest g) o.e
  let valid := checks && kids.length = (g.kids i).length && ((ap.zip V).all fun (y, V) => y.2.1.zs.all (v0 V · = 0)) && ports.all (fun e => x.port g e.1 = e.2) &&
    if x.br then (let y := trapdoor g.X.kt x.td; y.1.l ++ y.2.l = g.X.t0.l ++ g.X.t1.l) else x.root.l = x.out.l
  let E := kids.toArray.map fun o => let ρ := o.env g; let m := vk ρ ((results (verifier g o.id).y.1.1).drop 16)
    (ρ, (m.take 6 ++ (List.range 64).flatMap fun t => RootCheck.hints (xof cF) .empty .empty 1 (m.take 3 ++ [m[3]! ^^^ omK t, m[4]!, m[5]!])).toArray)
  let F := (Array.range 9000).map (frameV g i x)
  let q := env fun t => let n := t / 2 ^ 24; if n = 0 then (if t < 9000 then F[t]! else frameV g i x t) else if n < 8 then (E[n - 1]?.map (·.1.v (t % 2 ^ 24))).getD 0 else (E[n - 8]?.map (·.2.getD (t % 2 ^ 24) 0)).getD 0
  let A := ((q, a.Q, values q a.Q) :: (ap.zip V).zipIdx.map fun ((y, V), n) => (env (data n), y.2.1.ops, V)).toArray; let b := a.adv
  let w0 := fun c => let u := c / 256; let j := c % 256
    if 200 ≤ j then (let y := (A.getD (j - 200) (q, #[], #[])).1.v u; if b.isb (j - 200) u then RowChecker.bitK (y = 1) else y) else if u ≤ b.nv then (if c = 168 then 1 else 0) else
    let (ρ, p, V) := A.getD ((u - b.nv - 1) / b.S) (q, #[], #[])
    match p[(u - b.nv - 1) % b.S]! with | .app o l => fin cF off0 (inp ρ o (l.map (v0 V))) j | _ => 0
  let tm := fun r => match (A.getD (r / b.S) (q, #[], #[])).2.1[r % b.S]! with | .app o _ => Tm.app o .nil | _ => .nil
  -- Input.words, block by block; the words below 166 are read from one trace, as in LayoutChecks.hfS
  let mut n := 0; let mut d := 0
  for u in [0:3904] do
    let U := (Array.range 256).map fun j => ev w0 (b.dl tm (256 * u + j)); let W := (Array.range 256).map (fin cF off0 (U.getD · 0)); let z := (W.getD · 0)
    let T := (LayoutChecks.trc z).toArray; let half := fun h => T.getD (if h < 312 then h else 312 + (h - 312) / 5 * 6 + (h - 312) % 5) 0
    for j in [0:208] do
      if P.tm (256 * u + j) = 0 then
        n := n + 1; if (if j < 166 then half (2 * j + 1) ++ half (2 * j) else LayoutChecks.filS z j) ≠ w (256 * u + j) then d := d + 1
  pure s!"branch {x.br}, input valid {valid}, tables differ on {d} of {n} words"

def main (args : List String) : IO Unit := do
  let dir := args[0]!; let (c, _) ← setting dir; let rd := fun (x : String) => IO.FS.readBinFile s!"{dir}/{x}"
  let x ← load (c := c) dir; let g := gtH c x.z x.ct x.a x.key
  let planted ← System.FilePath.pathExists s!"{dir}/tau"; let τ ← (if planted then rd "tau" else pure .empty); let u := (List.range 8).map fun n => BitVec.ofNat 64 (wd τ n)
  let g := if planted then { g with X := { g.X with t0 := dg u 0, t1 := dg u 4 } } else g
  let reg := Task.spawn (prio := .dedicated) fun _ => g.ok
  for i in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19] do
    let G := tab 32 16384 (RecursiveVerifier.ProductDecider.Gm (x.z.b i)); let P := (readPlan fun q r => (G.getD q #[]).getD r []).run' (← rd s!"plan.{i}", 0)
    let st := statements c i (← readAdv dir i) (g.F i); let ap := appOf st; let a := adviceOf g i P ap
    let f := Task.spawn fun _ => okFile g.k (g.R.C i) P
    IO.println s!"id {i}: okInput {okInput g i P (ap.map (·.1)) a}, okHeader {okHeader g i P}, okApp {okApp g i (ap.map (·.1)) a}, okFold {okFold g i P (ap.map (·.1)) a}, okFile {f.get}, point of {P.n} entries; statements {st.map (·.1.name)}"
    let t ← rd s!"table.{i}"; let w := asg 256 t
    let kids ← (List.range (g.kids i).length).mapM fun j => do
      let b ← rd s!"child.{i}.{j}"; let u := fun n => BitVec.ofNat 64 (wd b n); pure (⟨(u 0).toNat, ⟨u 2, u 3, u 4, u 5⟩, b.toList.drop 48⟩ : Object)
    IO.println s!"  the prototype's step: rows {rowsB 256 t (g.R.C i) g.k false 12 ((List.range 8).map fun j => w (168 + j))}, {compare g i P ap a kids w}"
    let try' := fun (s : String) (g : Gt) (P : Plan) (ap : List ((Stm × List Nat) × Prog × Lay)) (f : Advice → Advice) =>
      let a := f (adviceOf g i P ap); IO.println s!"  changed, {s}: okInput {okInput g i P (ap.map (·.1)) a}, okHeader {okHeader g i P}, okApp {okApp g i (ap.map (·.1)) a}, okFold {okFold g i P (ap.map (·.1)) a}"
    if i = 10 ∧ !planted then
      try' "no ports for the calls that two statements share" g P (st.map fun (q, p, L) => ((⟨q.stm.zs, [], q.stm.port⟩, q.ports), { p with pub := [] }, L)) id
    if i = 11 ∧ !planted then
      IO.println s!"  changed, one bit of the child's proof: {compare g i P ap a (kids.map fun o => { o with e := o.e.modify 40000 (· ^^^ 1) }) w}"
      let b := g.R.C i; let O := offs b
      -- the coefficient of the first entry of a row whose words the program leaves alone
      let bump := fun (s n : Nat) => let r := ((List.range (wd b O[s]!)).filter fun r => let l := rowC b O[s]! r 0; l ≠ [] && l.all (P.tm ·.1 = 0)).getD n 0
        let p := O[s]! + 2 + wd b O[s]! + 4 * (if r = 0 then 0 else wd b (O[s]! + 1 + r)) + 1
        { g with S := g.S.map fun y => if y.id = i then { y with b := b.set! (8 * p) (b.get! (8 * p) ^^^ 2) } else y }
      try' "a coefficient of a linear constraint" (bump 35 3000) P ap id
      try' "a coefficient of a product" (bump 32 3000) P ap id
      try' "a coefficient of a sum of products" (bump 48 1000) P ap id
      try' "an assertion of the app left out" g P (ap.modify 2 fun ((s, n), p, L) => (({ s with zs := s.zs.tail }, n), { p with zs := p.zs.tail }, L)) id
      try' "an assertion added to the app" g P (ap.modify 2 fun ((s, n), p, L) => (({ s with zs := s.port.take 1 ++ s.zs }, n), { p with zs := (p.port.take 1).map (·.1) ++ p.zs }, L)) id
      try' "two ports of the app joined" g P (ap.modify 2 fun ((s, n), y) => ((s, n.dropLast ++ [n.head!]), y)) id
      try' "a term taken to vanish that the verifier does not test" g P ap fun a => { a with Z := fun n => if n = 1 then (a.ex 0)[4]! :: a.Z 1 else a.Z n }
      try' "another constant τ in the frame" { g with X := { g.X with t0 := { g.X.t0 with a := g.X.t0.a + 1 } } } P ap id
      try' "another rank for a child" { g with X := { g.X with lo := fun j => if j = 8 then 3 else g.X.lo j } } P ap id
      try' "two words of the root exchanged" g { P with st := P.st.take 8 ++ (P.st.drop 8).reverse } ap id
      try' "another word as the branch bit" g { P with br := P.st[0]! } ap id
      try' "two words of the accumulator exchanged" g { P with acc := (P.acc.take 2).reverse ++ P.acc.drop 2 } ap id
      let m := (List.range P.steps.size).find? fun m => match P.step m with | .solve k _ => k.ps = [] ∧ P.κ[0]! ∈ NodeHiding.Files.cols k.c | _ => false
      let G' := fun q r => (G.getD q #[]).getD r [] ++ if q = 3 ∧ r = (P.place (m.getD 0)).2 then [(P.br, NodeHiding.Files.kT 1)] else []
      try' "a challenge of the fold reads the branch bit" g ((readPlan G').run' (← rd s!"plan.{i}", 0)) ap id
      try' "two weights exchanged" g { P with weight := { P.weight with ps := P.weight.ps.reverse } } ap id
      try' "two claims exchanged" g { P with claim := { P.claim with ps := P.claim.ps.reverse } } ap id
    (← IO.getStdout).flush
  IO.println s!"registry: Gt.ok {reg.get}"
