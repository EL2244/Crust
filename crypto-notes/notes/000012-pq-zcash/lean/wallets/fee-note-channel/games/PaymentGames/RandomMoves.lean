import PaymentGames.LeakFunction
/-! Random lists of fair moves against the quantified forms Safe and Private (term-free moves only). -/
namespace Pay
variable {P : Proto T}
abbrev R := StateM UInt64
def rn (n : Nat) : R Nat := modifyGet fun s => let s := Term.mix s 12345; ((s >>> 11).toNat % max n 1, s)
def rsub (n k : Nat) : R (List Nat) := do let m ← rn (k + 1); if n == 0 then pure [] else pure ((← (List.range m).mapM fun _ => do pure (n - 1 - (← rn (min n 4)))).eraseDups)
def radv : R Adv := do pure ([some 0, some 0, some 0, none, none, some 1, some 2, some 4][← rn 8]!)
def rserver (w : World P) : R Srv := do
  let ns := ((w.sess.toList.flatMap (·.2.2.flatten)).map (·.db.name)).eraseDups ++ ["#coins"]
  let ks := fun (_ : Unit) => match w.top.vs.getLast? with | some (v, _) => w.newKeys v | none => []
  match ← rn 24 with
  | 5 => pure { drop := ← rsub w.vers.size 2, add := ← rsub w.vers.size 1, only := ns[← rn ns.length]? }
  | 6 => do let l := ks (); pure { spoil := l[← rn l.length]?, junk := (← rn 2) == 0 }
  | 8 => do let f := ((List.range w.blks.size).filter (!w.blks[·]!.ok)).getLast?
            let vs := (f.map fun b => (w.blks[b]!.vs.filter (·.2 + 1 == w.blks[b]!.bs.length)).map (·.1)).getD []
            pure { tip := f, drop := vs, add := vs }
  | 9 => pure { cold := true } | 11 => pure { unfiled := true }
  | 10 => pure { drop := [← rn w.vers.size].take w.vers.size, only := ns[← rn (ns.length + 3)]? }
  | 7 => pure { tip := some (← rn w.blks.size), drop := ← rsub w.vers.size 2 }
  | 0 => pure { tip := some (← rn w.blks.size) } | 1 => pure { drop := ← rsub w.vers.size 2 } | 2 => pure { add := ← rsub w.vers.size 2 }
  | 3 => pure { failAt := some (← rn 5) } | 4 => pure { fast := ← rn 3 } | _ => pure {}
def shuf (l : List Nat) : R (List Nat) := do pure (((← l.mapM fun x => do pure (← rn 1000, x)).mergeSort (·.1 ≤ ·.1)).map (·.2))
def open' (w : World P) : List Nat := ((List.range w.vers.size).filter fun v => w.vers[v]!.ab < 1000000 && !w.top.vs.any (·.1 == v)).reverse.take 5
/-- a short list of moves; payments, blocks and syncs are common, reorganisations shallow -/
def rmove (w : World P) : R (List Move) := do
  let p := 1 + (← rn 3); let na := w.addrs.size; let nv := w.vers.size; let np := w.apprs.size
  match ← rn 40 with
  | 0 | 1 | 2 => pure [.issue ([2, 2, 3, 1, 0][← rn 5]!) (← radv) ([1, 1, 3, 2, 0][← rn 5]!) (some 0) (← rserver w)]
  | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => do
    let a := na - 1 - (← rn (min na 3)); let q0 := (w.addrs[a]?.map (·.asker)).getD p
    let more := ((List.range na).filter fun b => b != a && w.addrs[b]!.asker == q0).take (if (← rn 4) == 0 then 2 else 0)
    let c1 ← rn 8; let c2 ← rn 8
    let as := if na == 0 || c1 == 0 then [] else a :: more ++ (if c2 == 0 then [a] else [])
    let to ← as.mapM fun a => do pure (a, ← rn 9, ← rn 2)
    let q ← if (← rn 10) == 0 then rn 4 else pure q0
    let k ← radv; let s ← rserver w
    match ← rn 6 with
    | 0 | 1 => pure [.pay q k to [] 40 s] | 2 => pure [.pay q k to [0, 1] 0 s] | 3 => pure [.pay q k to [999] 0 s]
    | _ => pure [.sync q k s, .pay q (some 0) to [998] 0 (← rserver w)]
  | 13 => pure [.build p (← radv) ((← rsub na 1).map (·, 5, 0)) [998]]
  | 14 | 15 | 16 => pure [.prove (← radv) (np - 1 - (← rn 3)) (1 + (← rn 2)) (← rserver w)]
  | 17 | 18 | 19 | 20 | 21 => pure [.sync p (← radv) (← rserver w)]
  | 22 | 23 | 24 | 25 | 26 | 27 | 28 => do let l ← shuf (open' w); pure [.mine (l.take (1 + (← rn 4)))]
  | 29 => do let b := 1 + (← rn 2); let up := (w.top.vs.filter (·.2 + b > w.ht)).map (·.1)
             pure [.mine ((← shuf (up ++ open' w)).take (← rn 4)) b, .idle (← rn 3)]
  | 30 => pure [.onto (w.blks.size - 1 - (← rn 5))]
  | 31 | 32 => pure [.fake ((← rsub nv 1) ++ [← rn nv]).eraseDups, .sync p (← radv) { tip := some w.blks.size, drop := ← rsub nv 1 }]
  | 33 => do let v ← rn nv; pure [.fake [v], .sync ((w.vers[v]?.map (w.apprs[·.ap]!.w)).getD p) (← radv) { tip := some w.blks.size, drop := [v], add := [v] }]
  | 34 | 35 => pure [.idle (1 + (← rn 6))]
  | 36 => pure [.alien p (← rn 3)]
  | 37 => do let a ← rn na; pure [.give a, .pay 0 none [(a, 3, 0)] [] 40]
  | 38 => pure [[.reveal p .inview, .reveal p .outview, .reveal p .issue, .corrupt p, .wipe][← rn 5]!]
  | _ => do let a := np - 1 - (← rn 2)
            pure [.job a, .raw a { ((w.vers.toList.filter (·.ap == a)).getLast?.map (·.u)).getD ⟨0, 1⟩ with anchor := w.ht }]
/-- one payer, two new payees: drafts, cold presses, batches, cancels -/
def rcold (w : World P) : R (List Move) := do
  let to := [[(0, 3, 0)], [(1, 4, 0)], [(0, 3, 0), (1, 4, 0)], [(1, 4, 0), (0, 3, 0)], []][← rn 5]!; let i := [1000 + (← rn 3)]; let np := w.apprs.size
  let k : Adv := [some 0, some 0, some 0, some 0, none, some 2][← rn 6]!
  match ← rn 12 with
  | 0 => pure [.pay 1 k to [] 40] | 1 => pure [.pay 1 (some 0) to i] | 2 => pure [.pay 1 k to [] 40 { cold := true }] | 3 => pure [.pay 1 (some 0) to i 0 { cold := true }]
  | 4 => pure [.build 1 (some 0) to i] | 5 | 6 => pure [.prove k (np - 1 - (← rn 4))] | 7 | 8 => pure [.idle (1 + (← rn 4)), .sync 1 (some 0)]
  | _ => do let l ← shuf (open' w); pure [.mine (l.take (1 + (← rn 3))), .sync 1 (some 0)]
def rrun (P : Proto T) (n : Nat) : R (World P) := do
  let cold := (← rn 4) == 0
  let E := [0, 0, 1, 4][← rn 4]! + max P.lag 1 + P.L + 1
  let mut w := World.init P { E }
  let l := P.lag + P.L
  let f := fund.take 5 ++ [.idle l] ++ fund.drop 5 ++ [.issue 2 (some 0) 1]
  for m in [f, f, f, f, f ++ [.pay 1 (some 0) [(0, 11, 0)] [998]] ++ settle l [4]][← rn 5]! do w := (((w.step m).flat 1).head?.map (·.2)).getD w
  if cold then w := (((w.step (.issue 3 (some 0) 1)).flat 1).head?.map (·.2)).getD w
  for _ in [0:n / 3 + (← rn (n - n / 3))] do
    for m in ← (if cold then rcold w else rmove w) do
      let l := (w.step m).flat 1
      w := (l[← rn l.length]?.map (·.2)).getD w
    if w.res.any (·.startsWith "prove") && (w.live true).any (·.1.startsWith "life") then return w      -- the life tests read the last move
  if (← rn 2) == 0 then w := (((w.step (.mine (← shuf (open' w)))).flat 1).head?.map (·.2)).getD w
  pure w
def safeAt (w : World P) : Val :=
  let ks := fun p => none :: (List.range (min 7 (w.snaps.filter (·.w == p)).size)).map some
  w.raise w.flags ⊻ w.norep ⊻ w.live true ⊻
  sup [1, 2, 3] (fun p => w.close p none true ⊻ sup (ks p) fun k => if (w.snapIx p k).isNone && w.burnt.contains p then [] else w.close p k false) ⊻
  sup (List.range w.addrs.size) (fun a => let x := w.addrs[a]!; if x.w == 0 || x.asker == 0 || !x.host then [] else sup ((ks x.asker).take 3) (w.send1 true a)) ⊻
  sup [1, 2, 3] fun p => let as := (List.range w.addrs.size).filter (w.addrs[·]!.asker == p)
    w.anySend p (some 0) (as.map (·, 1, 0)) [999] 0 ⊻ w.anySend p none ((as ++ as.take 1).map (·, 0, 1)) [] 30 ⊻ w.anySend p (some 1) [] [0, 1] 0
/-- drop moves while the flag stays (a few branches of chance are followed) -/
partial def shrink (P : Proto T) (E : Nat) (s : String) (ms : List Move) : List Move :=
  let bad := fun (l : List Move) => (l.foldl (fun ws m => let x := ws.flatMap fun w => ((w.step m).flat 1).map (·.2); x.take 2 ++ (x.drop 2).reverse.take 2) [World.init P { E }]).any fun w => (safeAt w).any (·.1 == s)
  let plainer := fun (m : Move) => match m with
    | .pay p k t i v x => if x.str == "" then (if k == some 0 then none else some (Move.pay p (some 0) t i v x)) else some (.pay p k t i v {})
    | .sync p k x => if x.str == "" then none else some (.sync p k {}) | .prove k a f x => if x.str == "" then none else some (.prove k a f {})
    | .issue p k q a x => if x.str == "" && k == some 0 then none else some (.issue p (some 0) q a {}) | _ => none
  let cs := (List.range ms.length).reverse.map ms.eraseIdx ++ (List.range ms.length).filterMap fun i => (plainer ms[i]!).map (ms.set i)
  match ((cs.map fun l => Task.spawn fun _ => (bad l, l)).map Task.get).find? (·.1) with | some (_, l) => shrink P E s l | none => ms
def fuzzSafe (P : Proto T) (seed runs len : Nat) (small := false) : IO Unit := do
  let ts := (List.range runs).map fun i => Task.spawn fun _ => let w := (rrun P len |>.run (seed * 1000003 + i).toUInt64).1; (w.cfg.E, (safeAt w).map (fun (s, p, _) => (s, p, w.moves)), (w.mined.filter fun (_, a, _) => a.w != 0 && !a.disp.isEmpty).length)
  let mut all : Val := []; let mut bad := 0; let mut paid := 0
  for t in ts do
    let (E, v0, n) := t.get
    let v := v0.filter fun x => !x.1.startsWith "box"
    paid := paid + n
    if !verdict v then bad := bad + 1
    all := all ⊻ (v.filter (!verdict [·])).map fun (s, _, t) => (s!"{s} (E = {E})", 1, .note E :: t)
  IO.println s!"fuzz {P.name}: {runs} runs of up to {len} moves, {paid} payments mined, {bad} lost"
  for (s, _, t) in all do
    if let .note E :: t := t then
      let l := if small then shrink P E ((s.splitOn " (E =").head!) t.reverse else t.reverse
      IO.println s!"  {s} :: {traceS l.reverse}"
      if small then IO.println s!"      {(l.foldl (fun (w, o) m => let x := (((World.step w m).flat 1).head?.map (·.2)).getD w; (x, o ++ [x.res.getD "ok"])) (World.init P { E }, [])).2}"
/-- plain scripts over a fixed shape; classes of equal L must have equal views -/
def rscript (n : Nat) : R (List Move) := do
  let mut s := fundL ++ [.issue 90 s0 91, .issue 90 s0 91]; let mut na := 2; let mut nv := 6; let mut np := 6
  for _ in [0:n] do
    match ← rn 13 with
    | 11 | 12 => s := s ++ [.mine (← shuf ((List.range nv).drop (nv - 3))), .sync 1 s0, .sync 3 s0]
    | 0 => s := s ++ [.issue 90 s0 91]; na := na + 1
    | 1 | 2 | 3 | 4 => if na > 0 then s := s ++ [.pay 91 (some 92) [(90 + na, 90, 0)] [np]]; nv := nv + 1; np := np + 1
    | 5 | 6 => s := s ++ [.mine (← rsub nv 2) (if (← rn 6) == 0 then 1 else 0)]
    | 7 => s := s ++ [.idle (1 + (← rn 4))]
    | 8 => if np > 6 then s := s ++ [.prove (some 92) (np - 1 - (← rn (min 2 (np - 6)))) 2]; nv := nv + 1
    | _ => s := s ++ [.sync 93 (some 92)]
  pure s
def fill (mem : Bool) (s : List Move) : R (List Move) := do
  let mut used : List Nat := []; let mut out : List Move := []; let mut ask : List Nat := []
  for m in s do
    let k : Adv := [none, some (1011 + (← rn (out.length - 10))), s0, s0, s0, s0, s0, s0][(← rn 8) + (if mem then 0 else 8)]?.getD s0
    match m with
    | .issue 90 .. => let q := [1, 1, 3][← rn 3]!; ask := ask ++ [q]; out := out ++ [.issue ([2, 4][← rn 2]!) k q]
    | .pay 91 _ [(a, _, _)] _ .. => do
      let a ← rn (a - 90); let p := ask[a]!
      let i := ((if p == 1 then [0, 1, 2] else [3, 4, 5]).filter (!used.contains ·)).head?
      used := used ++ i.toList
      let v := 11 + (← rn 2)
      out := out ++ [match i with | some i => .pay p (if k == none then s0 else k) [(a, v, 0)] [1000 + i] | none => .pay p k [(a, 11, 0)] [] 40]
    | .prove (some 92) a f _ => out := out ++ [.prove k a f]
    | .sync 93 .. => out := out ++ [.sync (1 + (← rn 4)) k]
    | m => out := out ++ [m]
  pure out
/-- no honest call follows a refused one -/
def oneFate (P : Proto T) (E : Nat) (s : List Move) : Bool :=
  let call := fun (m : Move) => m matches .pay .. | .prove .. | .issue .. | .sync ..
  (List.range s.length).all fun n => !call s[n]! || !(s.drop (n + 1)).any (· matches .pay .. | .prove ..) ||
    (runL [(1, World.init P { E })] (s.take (n + 1))).all fun (_, w) => w.res.all (· == "not provable")
def fuzzPriv (P : Proto T) (seed shapes fills len : Nat) (mem : Bool) (stop := true) : IO Unit := do
  let E := max 2 (P.lag + 1) + P.L + seed % 2 * 4
  let cs : List Coal := [⟨"chain", [], []⟩, ⟨"pool", [.pool], []⟩, ⟨"reads+pool", [.reads, .pool], []⟩, ⟨"holders", [.pool], [.give 0]⟩, ⟨"provers", [.pool], [.job 6]⟩, ⟨"union", [.pool, .reads, .reg, .svc], []⟩]
  let ts := (List.range shapes).map fun i => Task.spawn fun _ =>
    let ss := ((do let s ← rscript len; (List.range fills).mapM fun _ => fill mem s : R _).run (seed * 7919 + i).toUInt64).1
    let ss := ss.filter fun s => !stop || oneFate P E s
    cs.map fun c => let C := Role.chain :: .adv :: c.roles
      let ok := ss.filter fun s => plain P E (s ++ c.fin)
      let rows : List (Bool × Row) := ok.map fun s => (calm P E s, ⟨(items (ideal P E (s ++ c.fin)) C).map (·.2.2.d), views (runL [(1, World.init P { E })] (s ++ c.fin)) C, s ++ c.fin⟩)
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
/-- Event items should stand for a fate (a version is missing), not for a mark on a mined transaction:
    for the chain alone, the base leak + keep + the set of versions really mined must fix the view. -/
def fuzzFate (P : Proto T) (seed shapes fills len : Nat) (keep : List String) : IO Unit := do
  let E := max 2 (P.lag + 1) + P.L; let C := [Role.chain, .adv]
  let ts := (List.range shapes).map fun i => Task.spawn fun _ =>
    let ss := ((do let s ← rscript len; (List.range fills).mapM fun _ => fill true s : R _).run (seed * 7919 + i).toUInt64).1
    let rows : List Row := (ss.filter (plain P E)).flatMap fun s =>
      let L := ((items (ideal P E s) C).filter fun (n, k, _) => k == 0 || keep.contains n).map (·.2.2.d)
      (runL [(1, World.init P { E })] s).map fun (_, w) => ⟨(tup (w.blks.toList.map fun b => ns (b.vs.map (·.1)))).d :: L, [(1, (w.pat C).d)], s⟩
    (gapL rows (List.replicate 99 true), rows.length - (rows.map (·.L)).eraseDups.length)
  let mut cmp := 0; let mut bad := 0
  for t in ts do
    let ((d, wit), n) := t.get
    cmp := cmp + n
    if d > 1e-9 then
      bad := bad + 1
      if bad < 3 then if let some (x, y) := wit then IO.println s!"    {traceS (x.script.drop 11).reverse}\n    {traceS (y.script.drop 11).reverse}\n    {diffS P E [] x.script y.script}"
  IO.println s!"fuzz fate {P.name} keep {keep}: {shapes} shapes, {cmp} pairs, {bad} shapes differ"
end Pay
