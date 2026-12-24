import ExecutableRuns.WorldRun
import LedgerSpec.ScanDelivery
import LedgerSpec.PrunedValidator
import LedgerSpec.CoinSet
/-! One run each: later keys, built / scan (a toy KEM, run only), the pruned node, join on true and false data, the coin set. -/
open RunHarness PrimeDesign
abbrev FileSim := Sim (histFile .toy)
def twoKeys (s : FileSim) : IO Unit := do
  let k ← s.cast; let c := Cfg.toy; let sch := fun ht => if ht < 6 then (0, 7) else (1, 8); let br := fun (r : Str) => (r.headD 0).toNat
  let acc := fun (n : Nat) a Y (p : Str) => p.head? = some (.ofNat n) && accToy a Y p.tail
  let tx := fun (key b : Nat) (l : List Item) (ins : List TIn) => do
    let g ← s.grp k.A l ins; let x := { s.effOf [g] ins [] [] with rest := [.ofNat b] }; let (bd, r) ← s.bundle [g] x 1 (← s.tip) 0; let (sg, ts) ← s.approve { G := g, seeds := [k.a] } x
    let p : Pend := ⟨(bd, ts.map (·.2)), ← s.close (← s.merge r (← s.auths k.A (s.e x.m) ((List.range l.length).map (s.opening g)) sg 9 none)), []⟩
    pure ((s.txsOf p).map fun t => { t with stamp := t.stamp.map fun z => { z with proof := .ofNat key :: z.proof } })
  let run : IO _ := do pure ((later c (histFile c) sch br acc (← s.blocks.get).toList).run s.E)
  let out := fun (o : Item) => do pure [← s.sp o.o, ← s.to k.B (o.o.v - 5), ← s.own k.A 5 .fee]
  let a ← [50, 60, 70].mapM (s.own k.A ·); s.mine []; s.mineTx false (← tx 0 7 (a ++ [← s.own k.A 5 .fee]) [← s.coin k.a 185]); s.mineTx false (← tx 0 7 (← out a[0]!) []); s.skipTo 6
  let D0 := (← s.dag.get).toList; s.dag.set #[]; s.obs.set #[]
  for (key, b) in [(0, 8), (1, 7), (0, 7)] do let back ← s.save; s.mineTx false (← tx key b (← out a[1]!) []); IO.println s!"later: key {key}, branch {b} at height 6 taken {(← run).isSome}"; back
  s.mineTx false (← tx 1 8 (← out a[1]!) []); s.skipTo 13; s.mineTx false (← tx 1 8 (← out a[2]!) [])
  let D1 := (← s.dag.get).toList; let ow := (← run).getD []; let got := s.e ([D0, D1].mapM (stamps c _))
  s.dag.set (D0 ++ D1.map fun n => (n.1, n.2.1.map (· + D0.length), n.2.2.map (· + D0.length))).toArray
  let l ← s.check [k.a, k.b] [k.A, k.B] all
  IO.println s!"later: owed by key {ow.map (·.1)}, each in its own derivation {ow.all fun x => x.2 ∈ got.getD x.1 []}, nodes {D0.length} + {D1.length}; failed {(l.1.filter (!·.2)).map (·.1)} of {l.1.length}"
def finds (s : FileSim) : IO Unit := do
  let k ← s.cast; let (ns, _, _) ← s.honest k; let Q : Kem := ⟨2, fun a j => (a ^^^ j).toNat % 2, fun x => (x, x), fun e m => (m ^^^ e, m + 1), fun d u => some ((u ^^^ d) + 1)⟩
  let z ← s.rand; let f := fun i t => s.e do PrimeDesign.F (← PrimeDesign.F k.A.vr 8) i [z, num t]
  let jc : W := (s.e do PrimeDesign.F (← PrimeDesign.F k.A.vr 8) 9 [z]) ||| 2 ^ 255
  let line := fun (a : Acct) v => do let j := (← s.rand) >>> 128; pure (a, (⟨j, (s.e (a.addr j)).2.2, (s.e do keys Q a (Q.ix (← PrimeDesign.F a.vr 0) j)).1, ← s.rand, ← s.rand, v, 33⟩ : Payee))
  let ls := [← line k.B 30, ← line k.Q 20]; let es := ls.map fun y => s.e (y.2.entry Q z)
  let item := fun (a : Acct) (r : Role) j v rcm => do
    let o : Note := ⟨(s.e (a.addr j)).2.2, v, 0, rcm⟩; s.held.modify ((a, j, o) :: ·); pure (⟨r, o, if a = k.A then some j else none, ← s.rand, ← s.rand, 999, if r = .fee then 2 else 0⟩ : Item)
  let g ← s.grp k.A ([← s.sp ns[0]!, ← item k.A .out jc 25 (f 11 0), ← item k.A .fee jc 5 (f 11 1), ← s.to k.C 0, ← s.to k.C 0, ← s.to k.C 0] ++ (← (ls.zip es).mapM fun y => item y.1.1 .out y.1.2.j y.1.2.v y.2.2))
  let ws := [z, num 25 ^^^ f 10 0, num 5 ^^^ f 10 1, 1, s.e do PrimeDesign.F (← PrimeDesign.F k.A.vr 8) 14 [z]] ++ es.flatMap (·.1); let ok := fun (w : List W) => ((built Q g (s.effOf [g] [] [] (w.flatMap bytesOf)) (ls.map (·.2))).run s.E).isSome
  IO.println s!"built {ok ws}; with one memo word changed {(List.range ws.length).map fun i => ok (ws.modify i (· + 1))}"
  let p ← s.pay [{ G := g, seeds := [k.a] }] 2 (← s.tip) (memo := ws.flatMap bytesOf); let y := s.c.ep (← s.ht); s.mine [p]
  IO.println s!"scan finds values: payer {(s.e (scan Q k.A p.tx.1 y)).map (·.v)}, payees {[k.B, k.Q].map fun a => (s.e (scan Q a p.tx.1 y)).map (·.v)}, stranger {(s.e (scan Q k.C p.tx.1 y)).map (·.v)}"
def prune (s : FileSim) : IO Unit := do
  let k ← s.cast; let c := Cfg.toy; let (ns, _, old) ← s.honest k; s.mine [← s.actionFree k (← s.tip), ← s.actionFree k (← s.tip)]; s.mine []
  let p ← s.simple k.a ns[0]! k.B 9 (← s.tip); s.mine [p.1]; let v ← s.view.get; let n0 := v.ch.len
  for i in [1, 4, 5] do s.mine [(← s.simple k.a ns[i]! k.B 9 (← s.tip)).1]; s.mine []
  let bs := (← s.blocks.get).toList; let a := (← s.tip).2; let again := fun (q : Pend) => encBlock (s.txsOf { q with st := { q.st with a := a } })
  let tails := [bs.drop n0, bs.drop n0 ++ [again p.1], bs.drop n0 ++ [again old], bs.drop n0 ++ [encBlock (s.txsOf old)], [bs[n0 - 1]!], [bs[1]!], [bs[23]!], (bs.drop n0).take 2 ++ [bs[n0 - 1]!], bs.drop (n0 + 2)]
  let nd := fun (n : PrunedValidator.Nd) (ss : List Str) => ((ss.foldlM (fun (x : PrunedValidator.Nd × List (W × W)) u => do let y ← x.1.on c all 3 u; pure (y.1, x.2 ++ y.2)) (n, v.owed)).run s.E).map fun (x : PrunedValidator.Nd × _) => (x.1.now.pool, x.2)
  let vl := tails.map fun ss => ((ss.foldlM (onto c _ all) v).run s.E).map fun u => (u.ch.pool, u.owed)
  IO.println s!"validator on 9 tails (all proofs taken): {vl.map (·.isSome)}"
  let up := fun (n : PrunedValidator.Nd) (l : List Str) => must s.E "on" (l.foldlM (fun n u => do pure (← n.on c all 3 u).1) n)
  let n ← up (← must s.E "start" (PrunedValidator.start c)) (bs.take (n0 + 3)); IO.println s!"pruned node, 3 blocks on over a seam, 3 undone: agrees {tails.map (nd n.off.off.off) == vl}, log {n.log.length}"
  let t := (n0 / 4 - 1) * 4; let ls := (v.arch.drop t).map (·.map (·.2)); let g := (v.st.seen.reverse.lookup (c.ep t)).getD 0; let i := ls.findIdx (·.length = 2)
  for (w, g, ls) in [("true", g, ls), ("other entry", g + 1, ls), ("stamp dropped", g, ls.modify i List.tail), ("stamps swapped", g, ls.modify i List.reverse), ("word dropped", g, ls.modify (i + 2) (·.map List.tail)),
      ("old epoch emptied", g, ls.zipIdx.map fun x => if x.2 < 4 then [] else x.1), ("block split", g, (ls.modify i (·.take 1)).set (i + 1) (ls[i]!.drop 1)), ("moved over the seam", g, (ls.modify (i - 1) (· ++ ls[i]!)).set i []),
      ("block moved one on", g, (ls.set i []).set (i + 1) ls[i]!), ("short", g, ls.tail)] do
    match (PrunedValidator.join c n0 v.ch.pool g ls).run s.E with
    | none => IO.println s!"join {w}: refused"
    | some n => IO.println s!"join {w}: {if n.now.a = v.st.a then s!"anchor matches, agrees on all tails {tails.map (nd n) == vl}" else "anchor differs"}"
/-- The coin set beside forget and validate: a withdrawal makes a coin, a deposit spends it, a coinbase; then lies. -/
def coined (s : FileSim) : IO Unit := do
  let k ← s.cast; let c := Cfg.toy; let tk := k.a.tks.head!; let hk := k.hk.tks.head!; let iss := fun (_ : Nat) => 85; let safe := [k.a, k.b].flatMap (·.tks)
  let x0 : Eff := ⟨[⟨s.e (h .id [2, 0]), 85, hk.1, hk.2⟩], [(s.e (owner tk), 85)], [], 0, false, 0, [], 0, []⟩; let c0 : TIn := ⟨s.e do h .id [1, ← x0.txid, 0], 85, tk.1, tk.2⟩
  s.mineTx true [⟨⟨x0, [], 0, 0⟩, [toySign hk.1 hk.2 (s.e do h .tsig [← x0.m, ← h .id [2, 0]])], none⟩]; let o ← s.own k.A 80
  s.mine [← s.pay [{ G := ← s.grp k.A [o, ← s.own k.A 5 .fee] [c0], seeds := [k.a] }] 1 (← s.tip) (tin := [c0])]
  let p ← s.pay [{ G := ← s.grp k.A [← s.sp o.o, ← s.own k.A 5 .fee], seeds := [k.a] }] 2 (← s.tip) (tout := [(s.e (owner tk), 75)]); let ci : TIn := ⟨s.e do h .id [1, ← p.tx.1.eff.txid, 0], 75, tk.1, tk.2⟩
  let g ← s.grp k.A [← s.own k.A 70, ← s.own k.A 5 .fee] [ci]; let dep := fun (i : TIn) => do s.pay [{ G := g, seeds := [k.a] }] 3 (← s.tip) (tin := [i])
  let clear := fun (i : TIn) => let x : Eff := ⟨[i], [(9, i.amt)], [], 0, false, 0, [], 0, []⟩; (⟨⟨x, [], 0, 0⟩, [toySign i.alg i.key (s.e do h .tsig [← x.m, i.id])], none⟩ : Tx)
  let cb := fun (n v : Nat) => clear ⟨s.e (h .id [2, num n]), v, hk.1, hk.2⟩
  let all3 := fun (w : String) (t : List Tx) => do
    let bs := (← s.blocks.get).toList ++ [encBlock t]; let got := s.e (stamps c _ (← s.dag.get).toList); let acc := fun a Y (_ : Str) => decide ((a, Y) ∈ got)
    let u := (validate c (histFile c) acc bs).run s.E; let v := (forget c (histFile c) acc bs).run s.E; let z := (coins iss bs safe).run s.E
    IO.println s!"coins, {w}: forget {v.isSome}, coin set {z.isSome}, validate {u.isSome}; Free {!(v.isSome && z.isSome) || u.isSome}, Forgets {u.all fun u => v.any fun v => v.st.a = u.st.a ∧ v.st.seen = u.st.seen ∧ v.owed = u.owed ∧ v.ch.pool = u.ch.pool}"
    pure (bs, z, u)
  let _ ← all3 "coin spent in the block that makes it" (s.txsOf p ++ s.txsOf (← dep ci)); s.mine [p]
  let _ ← all3 "amount raised" (s.txsOf (← dep { ci with amt := 80 })); let _ ← all3 "another owner" [clear { ci with key := hk.2 }]; let n ← s.ht; let d := s.txsOf (← dep ci)
  let _ ← all3 "coinbase one above issuance and fee" (cb n 89 :: d); let _ ← all3 "coinbase of another height" (cb (n + 1) 1 :: d); s.mineTx true (cb n 88 :: d); s.skipTo 34
  let _ ← all3 "deposit mined again, proved anew" (s.txsOf (← dep ci)); let _ ← all3 "old coinbase again" [cb n 88]
  let (bs, some z, some u) ← all3 "honest" [] | throw (IO.userError "coins")
  let sh := (← s.presses.get).toList; let mut st : List Coin := []; let mut undo := true
  for b in (bs.map fun x => ((parse x).getD []).map (·.body)).zipIdx do
    let y := s.e (take iss (st, []) b); let r := s.e (take iss (st.reverse, st) b)
    undo := undo && r.1.isPerm y.1 && r.2 == st ++ y.2 && (y.1.filter (·.1 ∉ y.2.map (·.1)) ++ ((b.1.flatMap (·.eff.ins)).filter (·.id ≠ s.e (h .id [2, num b.2]))).map fun i => (i.id, s.e (owner (i.alg, i.key)), i.amt)).isPerm st; st := y.1
  IO.println s!"Coined: made {z.1.2.length}, held {z.1.1.length}; ids distinct {decide (z.1.2.map (·.1)).Nodup}, held unused {z.1.1.all fun k => u.ch.all.all (·.2.eff.pick [k.1] = [])}, sums {(z.1.1.map (·.2.2)).sum} + {u.ch.pool} <= {((List.range u.ch.len).map iss).sum}, safe coins left by a press {z.1.2.all fun k => k.2.1 ∉ z.2 || k ∈ z.1.1 || sh.any fun p => u.ch.all.any (·.2.eff = p.2.2.2.1) && (p.2.2.2.1.pick p.2.2.1.ins).any fun i => (i.id, i.amt) = (k.1, k.2.2)}; Undo on {bs.length} blocks {undo}"
def main : IO Unit := do twoKeys (← simFile envB3 .toy); finds (← simFile envB3 .toy); prune (← simFile envB3 .toy); coined (← simFile envB3 .toy)
