import PaymentGames.RandomMoves
import PaymentGames.WindowProtocol
/-! A leak test: L gets two more items, read from the run: "fat" (which visible versions use the thin slot)
    and "arrival" (fat entries on held addresses). The test so asks whether anything leaks beyond these two items; it is not the leak game, which the protocol loses.
    Payments crafted by the attacker (the template "craft") are outside this test. `reportL`, which runs the leak game itself, plays them. -/
namespace Pay
def extraL (P : Proto T) (E : Nat) (c : Coal) (s : List Move) : List UInt64 :=
  let C := Role.chain :: .adv :: c.roles
  let l := (runL [(1, World.init P { E })] s).map fun ((_, w) : Float × World P) =>
    let vis : List Nat := if C.contains .pool then (List.range w.vers.size).filter (fun (v : Nat) => w.vers[v]!.ab < 1000000) else (w.blks.toList.flatMap (fun (b : Blk) => b.vs.map Prod.fst)).eraseDups
    let ap := fun (v : Nat) => w.apprs[w.vers[v]!.ap]!
    let held := fun (x : AddrI) => x.held || C.contains .link
    (ns (vis.map fun v => b2n (nth (ap v).d.ev 2 != nil0)), tup (vis.map fun v => ns ((FeeNoteProtocol.toOf (ap v).d.ev).map fun ((a, _) : T × T) => ((w.addrs.findIdx? fun (x : AddrI) => held x && x.a.str == a).map (· + 1)).getD 0)))
  [(srt (l.map (·.1)).eraseDups).d, (srt (l.map (·.2)).eraseDups).d]
/-- the fat bit in closed form, from the ideal run alone: for each request its lead and the request whose baton it spends -/
def batons (p : FeeParams) (I : Ideal) : List (Option Nat × Option Nat) :=
  I.reqs.toList.foldl (fun l q =>
    let seen := fun r => (I.htIn (q.st.seen.filter q.m.contains) r)
    let top := q.st.ids.length - 1; let shut := if p.bare then (top - p.A - p.M - p.L) / I.E else top / I.E
    let free := fun a => (l.zipIdx.reverse.find? fun ((ld, _), r) => I.reqs[r]!.p == q.p && ld == some a && (seen r).any (· + p.A ≤ q.ht) && q.ht / I.E < (if p.clear then (seen r).getD 0 else I.reqs[r]!.ht) / I.E + p.life &&
      l.zipIdx.all fun ((_, b), u) => b != some r || ((seen u).isNone && !(q.st.reqs.contains u && shut ≤ I.reqs[u]!.ht / I.E + 3))).map (·.2)
    l ++ [match q.to.findSome? fun t => (free t.1).map (t.1, ·) with | some (a, r) => (some a, some r) | none => (q.to.head?.map (·.1), none)]) []
def closed (p : FeeParams) (mode : Nat) : IO Unit := do
  let P := fb p T; let E := max 2 (P.lag + 1) + P.L
  for t in templates P E mode do
    let ss := t.st.foldl (fun l o => l.flatMap fun s => o.map (s ++ ·)) [[]]
    let bad := ((ss.map fun s => Task.spawn fun _ => (s, (runL [(1, World.init P { E })] s).all fun (_, w) =>
      (w.apprs.toList.zip (batons p (ideal P E s))).all fun (a, b) => a.w == 0 || (nth a.d.ev 2 != nil0) == b.2.isSome)).map Task.get).filter (!·.2)
    IO.println s!"  {t.name}: {ss.length} scripts, {bad.length} differ {(bad.take 1).map fun x => traceS (x.1.drop 11).reverse}"
/-- the same two items from the ideal run -/
def extraI (p : FeeParams) (E : Nat) (c : Coal) (s : List Move) : List UInt64 :=
  let I := ideal (fb p T) E s; let b := batons p I
  let vis := if c.roles.contains .pool then (List.range I.vers.size).filter (I.vers[·]!.2.2.2.2 < 1000000) else (I.blks.toList.flatMap (·.2.map (·.1))).eraseDups
  let fat := fun (v : Nat) => let l := b[I.vers[v]!.1]!.1; let t := b[I.vers[v]!.1]!.2; let to := (I.rq v).to.map Prod.fst; if t.isSome then to.erase (l.getD 0) else to
  [(ns (vis.map fun (v : Nat) => b2n b[I.vers[v]!.1]!.2.isSome)).d, (tup (vis.map fun v => ns ((fat v).map fun a => if I.held.contains a || c.roles.contains .link then a + 1 else 0))).d]
def reportF (p : FeeParams) (real : Bool) (mode : Nat) (only : List String := []) : IO Unit := do
  let P := fb p T
  let E := max 2 (P.lag + 1) + P.L; let nm := [("fat", 0), ("arrival", 0)] ++ names
  for t in templates P E mode do
    if (only.isEmpty || only.contains t.name) && t.name != "craft" then
      let rows := enum E t.cs t.st 4 [(1, World.init P { E })] []
      IO.println s!"  [{t.name}] {rows.length} scripts"
      for (c, i) in t.cs.zipIdx do
        let rs := (rows.map fun r => Task.spawn fun _ => let r := r[i]!; { r with L := (if real then extraL P else extraI p) E c r.script ++ r.L }).map Task.get
        let need := fun (S : List Bool) => let S := (List.range nm.length).reverse.foldl (fun S i => let S' := S.set i false; if i != 2 && S[i]! && (gapL rs S').1 ≤ 1e-9 then S' else S) S
          ((nm.zip S).filter (·.2)).map (·.1.1)
        let S0 := nm.map fun (n, k) => k == 0 && n != "first" && n != "opening tag"; let S1 := nm.map fun (n, k) => k == 0 || !barred n mode; let S2 := nm.map fun _ => true
        if (gapL rs S0).1 ≤ 1e-9 then IO.println s!"    {c.name}: PASS {need S0}{nclass rs S0}"
        else if (gapL rs S1).1 ≤ 1e-9 then IO.println s!"    {c.name}: NAMED {need S1}{nclass rs S1}"
        else match gapL rs S1 with
          | (d, some (x, y)) => IO.println s!"    {c.name}: FAIL {if (gapL rs S2).1 ≤ 1e-9 then need S2 else []} adv {d}\n      {traceS (x.script.drop 11).reverse}\n      {traceS (y.script.drop 11).reverse}\n        {diffS P E c.roles x.script y.script}"
          | _ => pure ()
        (← IO.getStdout).flush
/-- fuzzPriv, with fat and arrival (ideal) hashed into the item base -/
def fuzzF (p : FeeParams) (seed shapes fills len : Nat) (mem : Bool) (stop := true) : IO Unit := do
  let P := fb p T
  let E := max 2 (P.lag + 1) + P.L + seed % 2 * 4
  let cs : List Coal := [⟨"chain", [], []⟩, ⟨"pool", [.pool], []⟩, ⟨"reads+pool", [.reads, .pool], []⟩, ⟨"holders", [.pool], [.give 0]⟩, ⟨"provers", [.pool], [.job 6]⟩, ⟨"union", [.pool, .reads, .reg, .svc], []⟩]
  let ts := (List.range shapes).map fun i => Task.spawn fun _ =>
    let ss := ((do let s ← rscript len; (List.range fills).mapM fun _ => fill mem s : R _).run (seed * 7919 + i).toUInt64).1
    let ss := ss.filter fun s => !stop || oneFate P E s
    cs.map fun c => let C := Role.chain :: .adv :: c.roles
      let ok := ss.filter fun s => plain P E (s ++ c.fin)
      let rows : List (Bool × Row) := ok.map fun s => (calm P E s, ⟨((items (ideal P E (s ++ c.fin)) C).map (·.2.2.d)).modify 0 ((extraI p E c (s ++ c.fin)).foldl Term.mix), views (runL [(1, World.init P { E })] (s ++ c.fin)) C, s ++ c.fin⟩)
      let S : Nat → List Bool := fun mode => names.map fun (n, k) => k == 0 || (!barred n mode && (tags c).any fun x => P.named.contains s!"{n}@{x}")
      let g0 := gapL ((rows.filter (·.1)).map (·.2)) (S 0); let g2 := gapL (rows.map (·.2)) (S 2)
      let cl := (rows.map fun (_, r) => (r.L.zip (S 2)).foldl (fun h ((x, b) : UInt64 × Bool) => if b then Term.mix h x else h) 1).eraseDups.length
      (c, if g0.1 > 1e-9 then g0 else g2, rows.length - cl)
  let mut seen : List String := []; let mut cmp := 0; let mut bad := 0
  for t in ts do
    for (c, (d, wit), n) in t.get do
      cmp := cmp + n
      if d > 1e-9 then
        bad := bad + 1
        if seen.count c.name < 2 then
          seen := c.name :: seen
          if let some (x, y) := wit then IO.println s!"  {c.name} {d}\n    {traceS (x.script.drop 11).reverse}\n    {traceS (y.script.drop 11).reverse}\n    {((names.zip (x.L.zip y.L)).filter fun (_, a, b) => a != b).map (·.1.1)}\n    {diffS P E c.roles x.script y.script}"
  IO.println s!"fuzz leak {P.name}: {shapes} shapes, {cmp} pairs with equal L, {bad} classes differ"
end Pay
