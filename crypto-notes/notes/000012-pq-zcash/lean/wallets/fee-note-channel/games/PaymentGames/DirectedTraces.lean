import PaymentGames.GameScenes
import PaymentGames.WindowProtocol
/-! Directed traces, each run on the protocol (FB: bare reads; TV: a true-or-void read box) and on the mutant that its name begins with. Controls name no mutant; some traces raise losing flags on the protocol itself. -/
namespace Pay.DirectedTraces
open ChannelBox FeeNoteProtocol
variable (p : FeeParams)
abbrev Wd := World (fb p T)
def adv (n : Nat) : T := .atom "adv" n
def k1 : Keys T := keysOf (seed 1) nil0
def str (w : Wd p) (a := 0) : T := w.addrs[a]!.a.str
def sh (w : Wd p) : Short T := (shortOf (str p w)).getD ⟨nil0, nil0⟩
def big (w : Wd p) : Credit T := ((w.lastRec 1).live.mergeSort (·.note.v ≥ ·.note.v)).head!
def cr (a : Note T × Owner T) : Credit T := ⟨a.1, a.2, 0, none, nil0⟩
def skel (au : Owner T) (z : Nat) (ins : List (Credit T)) (vin : Nat) (vs : List Nat) (w em : Nat) : Eff T :=
  let is := ins.zipIdx.map fun (g, i) => g.toIn (adv (z + i)); let ext := if vin > 0 then some (adv (z + 9)) else none
  let rho := match is with | g :: _ => rhoIn g.th g.note.cm | _ => rhoExt (adv (z + 9))
  let vs := vs ++ [(ins.map (·.note.v)).sum + vin - vs.sum - w]
  { ins := is, au, ext, vin, outs := vs.zipIdx.map fun (u, i) => ⟨⟨adv 1, u, padK rho (adv (z + 4 + i)), adv 2⟩, rho, adv (z + 4 + i)⟩, fc := ⟨adv 3, w, nil0, adv 4⟩, cap := 2
    theta := adv (z + 8), al := adv (z + 7), memo := nil0, win := some em, ord := List.range (is.length + vs.length) }
def opening (f : Eff T) (cm : T) (x : Nat) (b : T) : T := tup [cm, num x, f.al, tup ((cells f).getLastD default).1, b, last f]
/-- the host of wallet 1 presses a payment of 5 on address 0, proves it, and it is mined -/
def plan (w : Wd p) (z : Nat) (ins : List (Credit T)) (x : Nat) (e : T) (g h : Eff T → Eff T := id) (wv := 2) (em := 0) (rev := false) : Eff T × List Move :=
  let a := if e == nil0 then str p w else (sh p w).toW
  let f := h ((seal' p k1 (skel ⟨k1.au, nil0, nil0, nil0, none⟩ z (if rev then ins else ins.reverse) 0 [5] wv (max em (w.ht / 2 + 2))) [(a, txt 0)] x (e != nil0) g).getD default)
  (f, [.press 1 f (tup [tup [tup [a, txt 0]], num x, e]), .raw w.apprs.size ⟨w.ht, 1⟩, .mine [w.vers.size]])
def go (ms : List Move) (ks : List (Wd p → List Move)) : Tr (Wd p) :=
  ks.foldl (fun t k => t.bind fun w => w.steps (k w)) ((World.init (fb p T) { E := 2 }).steps ms)
def c0 : List Move := pre0 ++ [.give 0, .corrupt 1]
def c1 : List Move := pre1 0 ++ [.give 0, .corrupt 1]
def myBat (w : Wd p) : Credit T × T := ((derive p (tup [k1.au, k1.vr]) 2 (w.snap 1 (some 0)).st.F).bats.head?.map (·.2)).getD default
def memoSet (i : Nat) (y : T → T) (f : Eff T) : Eff T := { f with memo := tup ((lst f.memo).modify i y) }
def jk (t : T) : T := cut (size t) (adv 90)
/-- the fee note of the last mined version, as the baton (cm, x) -/
def feeIn (w : Wd p) (cm : T) (x : Nat) : Credit T := cr (bat p k1 (sh p w) cm x (w.vers.back!.x.desc.getLastD nil0) 1)
def lastF (w : Wd p) : Eff T := w.apprs.back!.d.eff
def gift : Note T × Owner T := held k1 (adv 60) (adv 61) (adv 62) (padK (rhoExt (adv 209)) (adv 204)) 7
def capTo (n : Nat) (f : Eff T) : Eff T := { f with cap := n }
def giftRun (wv : Nat) (cap := 2) := go p c0 [fun w => let f := skel aOwner 200 [] 9 [] 2 9; [.file { f with outs := f.outs.map ({ · with note := gift.1 }) } ⟨w.ht, 1⟩, .mine [w.vers.size]],
  fun w => (plan p w 100 [cr gift] 30 nil0).2,
  fun w => let f := lastF p w; let cm := f.outs.head!.note.cm; (plan p w 300 [big p w, feeIn p w cm 30] 30 (opening f cm 30 (adv 60)) (capTo cap) (wv := wv)).2]
def traces : List (String × (Unit → Tr (Wd p))) := [
  ("C1", fun (_ : Unit) => go p c0 [fun w => (plan p w 100 [big p w] 0 nil0 (fun f => { f with outs := f.outs.modify 0 fun o => { o with note.rcm := adv 5 } })).2]),
  ("C1c", fun (_ : Unit) => go p c0 [fun w => (plan p w 100 [big p w] 0 nil0 (fun f => { f with outs := f.outs.modify 1 fun o => { o with note.rcm := adv 5 } })).2]),
  ("C20", fun (_ : Unit) => go p c0 [fun w => (plan p w 100 [big p w] 0 nil0 id (memoSet 0 fun _ => fix 2 (num 0))).2]),
  ("C21", fun (_ : Unit) => go p c1 [fun w => (plan p w 100 [big p w, (myBat p w).1] 0 (myBat p w).2 id (memoSet 1 jk)).2]),
  ("C22", fun (_ : Unit) => go p c0 [fun w => (plan p w 100 [big p w] 0 nil0 id (memoSet 2 jk)).2]),
  ("C23", fun (_ : Unit) => go p c0 [fun w => (plan p w 100 [big p w] 0 nil0 id (memoSet 3 fun t => tup ((lst t).map jk))).2]),
  ("C3", fun (_ : Unit) => go p c0 [fun w => (plan p w 100 [big p w] 0 nil0 (fun f => { f with fc := (bat p k1 (sh p w) (adv 5) 30 nil0 2).1 })).2 ++ [.sync 1 s0],
     fun w => let f := lastF p w; (plan p w 300 [big p w, feeIn p w (adv 5) 30] 0 (opening f (adv 5) 30 f.au.bl)).2]),
  ("C3w", fun (_ : Unit) => giftRun p 30), ("gift (control)", fun (_ : Unit) => giftRun p 2), ("gift, then feemax 20 (named loss)", fun (_ : Unit) => giftRun p 20 20),
  ("C4p", fun (_ : Unit) => go p c1 [fun w => (plan p w 100 [big p w, (myBat p w).1] 0 (myBat p w).2 (rev := true)).2]),
  ("norewind", fun (_ : Unit) => go p (pre0 ++ [.pay 1 s0 [(0, 5, 0)] [1000], .mine [4], .sync 1 s0, .pay 1 s0 [(0, 5, 0)] [1001], .mine [5], .sync 1 s0, .sync 2 s0 { drop := [4] }, .pay 1 s0 [(0, 5, 0)] [1002], .mine [6]]) []),
  ("C45", fun (_ : Unit) => go p c1 [fun w => (plan p w 100 [big p w] 0 (myBat p w).2).2]),
  ("C4", fun (_ : Unit) => go p c0 [fun w => (plan p w 100 [big p w] 0 nil0).2 ++ [.sync 1 s0], fun w => let f := lastF p w
     (plan p w 300 [big p w, cr (own k1 3 f.outs.getLast!.note.psi (w.vers.back!.x.desc.getLastD nil0) 1)] 0 (opening f (adv 5) 30 f.au.bl)).2]),
  ("C5", fun (_ : Unit) => let b := fun w => bat p k1 (sh p w) (adv 5) 30 (padK (rhoExt (adv 209)) (adv 204)) 1
     go p c0 [fun w => let f := skel aOwner 200 [] 3 [] 2 9; [.file { f with outs := f.outs.map ({ · with note := (b w).1 }) } ⟨w.ht, 1⟩, .mine [w.vers.size]],
     fun w => let f := w.apprs[0]!.d.eff; (plan p w 300 [big p w, cr (b w)] 0 (opening f (adv 5) 30 f.au.bl)).2]),
  ("C5a", fun (_ : Unit) => go p c0 [fun w => [.file { skel aOwner 200 [] 3 [] 2 9 with fc := (bat p k1 (sh p w) (adv 5) 30 nil0 2).1 } ⟨w.ht, 1⟩, .mine [w.vers.size]],
     fun w => (plan p w 300 [big p w, feeIn p w (adv 5) 30] 0 (opening (lastF p w) (adv 5) 30 aOwner.bl)).2]),
  ("C6", fun (_ : Unit) => go p c0 [fun w => (plan p w 100 [big p w] 3 nil0).2 ++ [.idle 8, .sync 1 s0], fun w => (plan p w 300 [big p w, (myBat p w).1] 0 (myBat p w).2).2]),
  ("thin past x, edge (control)", fun (_ : Unit) => go p c0 [fun w => (plan p w 100 [big p w] 4 nil0).2 ++ [.sync 1 s0], fun w => (plan p w 300 [big p w, (myBat p w).1] 0 (myBat p w).2).2.take 1 ++ [.idle 5],
     fun w => [.raw (w.apprs.size - 1) ⟨w.ht, 1⟩, .idle 1, .mine [w.vers.size]]]),
  ("C6e", fun (_ : Unit) => go p c0 [fun w => (plan p w 100 [big p w] 3 nil0).2 ++ [.sync 1 s0], fun w => (plan p w 300 [big p w, (myBat p w).1] 0 (myBat p w).2).2.take 1 ++ [.idle 5],
     fun w => [.raw (w.apprs.size - 1) ⟨w.ht, 1⟩, .idle 1, .mine [w.vers.size]]]),
  ("xfree", fun (_ : Unit) => go p c0 [fun w => (plan p w 100 [big p w] 3 nil0).2 ++ [.idle 8, .sync 1 s0], fun w => (plan p w 300 [big p w, (myBat p w).1] 0 (tup ((lst (myBat p w).2).set 1 (num 99)))).2]),
  ("capx", fun (_ : Unit) => go p c0 [fun w => (plan p w 100 [big p w] 99 nil0).2 ++ [.idle 16, .sync 1 s0], fun w => (plan p w 300 [big p w, (myBat p w).1] 0 (myBat p w).2).2]),
  ("locked (a request names a locked baton)", fun (_ : Unit) => go p (pre1 0 ++ [.pay 1 s0 [(0, 5, 0)] [1001]]) [fun w => [.pay 1 s0 [] [(w.lastRec 1).live.idxOf (myBat p w).1] 2, .mine [6, 5]]]),
  ("sweep (a free baton)", fun (_ : Unit) => go p (pre1 0) [fun w => [.pay 1 s0 [] [1, (w.lastRec 1).live.idxOf (myBat p w).1] 2, .mine [5]]]),
  ("many (three dead batons beside a coin)", fun (_ : Unit) => go p (pre0 ++ [.pay 1 s0 [(0, 5, 0)] [1000], .pay 1 s0 [(0, 5, 0)] [1001], .pay 1 s0 [(0, 5, 0)] [1002], .mine [4, 5, 6], .idle 14, .sync 1 s0])
     [fun w => [.pay 1 s0 [] (((w.lastRec 1).live.zipIdx.filter fun (g, _) => g.ht == 2 && g.note.v == 1).map (·.2)) 2, .mine [7]]]),
  ("eager (nf denied once, then the link goes on)", fun (_ : Unit) => go p (pre0 ++ [.pay 1 s0 [(0, 5, 0)] [1000], .mine [4], .sync 1 s0, .pay 1 s0 [(0, 5, 0)] [1001], .mine [5], .sync 1 s0,
     .sync 1 (some 7) { drop := [4, 5], only := some "nf" }, .pay 1 (some 1) [(0, 5, 0)] [1002], .mine [6]]) []),
  ("eager (other software spends a baton)", fun (_ : Unit) => go p (pre1 0) [fun w => [.alien 1 ((w.lastRec 1).live.idxOf (myBat p w).1), .mine [5]]]),
  ("eager (a host pays from an aged baton alone; named loss)", fun (_ : Unit) => go p c0 [fun w => (plan p w 100 [big p w] 99 nil0 (capTo 20) (wv := 20)).2 ++ [.idle 14, .sync 1 s0], fun w => (plan p w 300 [(myBat p w).1] 0 nil0).2]),
  ("nu0 (all ν equal: only repeats may show)", fun (_ : Unit) => go p (pre0 ++ [.pay 1 s0 [(0, 5, 0), (0, 6, 0)] [1000], .pay 3 s0 [(0, 5, 0)] [1003], .mine [4, 5], .sync 2 s0, .pay 1 s0 [(0, 5, 0)] [1001], .mine [6]]) []),
  ("noown", fun (_ : Unit) => go p pre0 []),
  ("nolock", fun (_ : Unit) => go p (pre1 0 ++ [.pay 1 s0 [(0, 5, 0)] [1001], .pay 1 s0 [(0, 5, 0)] [1002], .mine [5, 6]]) []),
  ("noprove", fun (_ : Unit) => go p (pre1 0 ++ [.pay 1 s0 [(0, 5, 0)] [1001], .pay 1 (some 2) [(0, 5, 0)] [1002], .prove (some 2) 6, .mine [5, 6, 7]]) []),
  ("nohash", fun (_ : Unit) => go p (pre1 0 ++ [.mine [] 1, .idle 1]) []),
  ("openonly", fun (_ : Unit) => go p (pre1 0 ++ [.pay 1 s0 [(0, 5, 0)] [1001], .mine [5], .idle 1, .sync 1 s0, .sync 2 s0 { drop := [5] }, .pay 1 s0 [(0, 5, 0)] [1002], .mine [6]]) []),
  ("openonly (own note)", fun (_ : Unit) => go p (pre1 0 ++ [.pay 1 s0 [(0, 5, 0)] [1001], .mine [5], .idle 1, .sync 1 s0, .sync 1 (some 1) { drop := [5], only := some "nf" }, .pay 1 (some 1) [(0, 5, 0)] [1005], .mine [6]]) []),
  ("alone (a baton funds the payment)", fun (_ : Unit) => go p (pre0 ++ [.pay 1 s0 [(0, 5, 0)] [1000], .prove s0 4 0, .mine [5], .sync 1 s0]) [fun w => [.pay 1 s0 [(0, 0, 0)] [(w.lastRec 1).live.idxOf (myBat p w).1], .mine [6]]]),
  ("live (a copy in a fake block retires the link)", fun (_ : Unit) => go p (pre1 0 ++ [.pay 1 s0 [(0, 5, 0)] [1001], .idle 1, .mine [5], .sync 1 s0, .fake [5], .sync 2 s0 { tip := some 5, drop := [5], add := [5] },
     .sync 2 s0 { tip := some 5 }, .pay 1 s0 [(0, 5, 0)] [1002], .mine [6]]) []),
  ("anyht (the pair is served from a fake height)", fun (_ : Unit) => (World.init (fb p T) { E := 12 }).steps (pre1 0 ++ [.pay 1 s0 [(0, 5, 0)] [1001], .mine [5], .sync 1 s0, .pay 1 s0 [(0, 5, 0)] [1002], .mine [6], .sync 1 s0,
     .fake [5], .sync 2 s0 { tip := some 5, drop := [5], add := [5], only := some "cel" }, .pay 1 s0 [(0, 5, 0)] [999], .mine [7]])),
  ("marked keys (control)", fun (_ : Unit) => go p (pre0 ++ [.pay 1 s0 [(0, 20, 0)] [1000], .mine [4], .sync 2 s0, .pay 2 s0 [] [999], .mine [5], .idle 6, .sync 2 s0, .sync 2 none { drop := [4] }, .pay 2 (some 1) [] [999], .mine [6]]) []),
  ("rewind (control)", fun (_ : Unit) => go p (pre1 0 ++ [.pay 1 s0 [] [1001], .idle 8, .sync 1 s0, .mine [5] 8, .idle 9]) []),
  ("files (control)", fun (_ : Unit) => go p (pre1 0) [fun w => [.alien 1 ((w.lastRec 1).live.idxOf (myBat p w).1), .mine [5], .idle 4]]),
  ("pair 0 (control)", fun (_ : Unit) => go p (pre1 0) [fun w => [.pay 1 s0 [] [(w.lastRec 1).live.idxOf (myBat p w).1] 2, .mine [5]]]),
  ("nodig", fun (_ : Unit) => go p (pre0 ++ [.pay 1 s0 [(0, 5, 0)] [1000], .mine [4], .sync 1 s0, .sync 2 s0 { drop := [4] }, .pay 1 s0 [(0, 5, 0)] [1001], .mine [5]]) []),
  ("noowe", fun (_ : Unit) => go p (pre0 ++ [.pay 1 s0 [(0, 5, 0)] [1000], .mine [4], .sync 1 s0, .sync 2 s0 { drop := [4], only := some "ent" }, .pay 1 s0 [(0, 5, 0)] [1001], .mine [5]]) []),
  ("nokey", fun (_ : Unit) => go p (pre0 ++ [.issue 4 s0 3, .pay 1 s0 [(0, 5, 0)] [1000], .pay 3 s0 [(1, 5, 0)] [1003], .mine [4, 5], .sync 1 s0, .sync 2 s0 { drop := [4], only := some "ent" }, .pay 1 s0 [(0, 5, 0)] [1001], .mine [6]]) []),
  ("twelve payees (control)", fun (_ : Unit) => go p (pre0 ++ [.pay 1 s0 ((List.range 12).map fun _ => (0, 2, 0)) [1000], .mine [4]]) []),
  ("nopath", fun (_ : Unit) => go p (pre1 0 ++ [.pay 1 s0 [(0, 5, 0)] [1001], .idle 1, .sync 2 s0 { add := [5] }, .sync 1 none, .pay 1 s0 [(0, 5, 0)] [1002], .mine [6]]) []),
  ("nofiled", fun (_ : Unit) => go p (pre0 ++ [.give 0, .sim 0 none false [(0, 5, 0)] [] 40]) [fun w => [.file (memoSet 0 (fun _ => fix 2 (num 3)) w.sims.head!.1.eff) ⟨w.ht, 1⟩, .mine [4],
     .sync 2 s0 { unfiled := true }, .sync 2 s0, .pay 2 s0 [] [999], .mine [5]]]),
  ("nocm", fun (_ : Unit) => go p (pre0 ++ [.give 0, .sim 0 none false [(0, 5, 0)] [] 40]) [fun w => let f := w.sims.head!.1.eff; let K := chanOf c (keysOf (seed 0) nil0).ovk (sh p w); let n := f.outs.head!.note
     [.file { f with memo := subst (mk K (sh p w) n.psi 5 (if p.clear then 2 ^ 24 - 1 else 4) (txt 0)).2 (mask (eKey c (nkey c K n.psi) n.cm "") (tup [wd 9 0, fix 32 (txt 0)])) f.memo } ⟨w.ht, 1⟩, .mine [4]]])]
def flags (n : String) : String := match (traces p).lookup n with
  | some t => let t := t (); let v := t.val safeAt
    s!"{if verdictTV v then "pass" else "LOSS"} mined {(t.flat 1).map (·.2.top.vs.length)} {GameTraces.nm (v.filter fun x => !["note", "box", "count: payment words", "extra life"].any (x.1.startsWith ·) && !x.1.endsWith "new payment")}"
  | none => ""
def main (clear : Bool) : IO Unit := do
  for (n, _) in traces {} do IO.println s!"{n}: FB {flags { life := 2, clear } n} | TV {flags { life := 2, bare := false, clear } n} | mutant {flags { life := 2, clear, mu := [(n.splitOn " ").head!] } n}"
  let P := fb { clear } T; let e := fun a i => Move.pay 1 s0 [(a, 5, 0)] [i]
  let fin := fun (ms : List Move) => (((World.init P { E := 8 }).steps ms).flat 1).map fun ((_, w) : Float × World P) => (w.res, w.top.vs.map Prod.fst, w.apprs.toList.map fun (a : Appr) => (nth a.d.ev 2 != nil0).toNat)
  let x := pre1 0 ++ [e 0 1001, .mine [] 1]
  IO.println s!"refork, X back at its fee: {fin (x ++ [.mine [4], .prove s0 5, .mine [6]])}; at another fee: {fin (x ++ [.prove s0 4 2, .mine [6], .prove s0 5])}"
  IO.println s!"burst of 3, twice: {fin (pre1 0 ++ rep 3 [.pay 1 s0 [(0, 5, 0)] [] 40] ++ [.mine [5, 6, 7], .sync 1 s0] ++ rep 3 [.pay 1 s0 [(0, 5, 0)] [] 40])}"
  let pr := fun (q : FeeParams) (C : List Role) (s : Nat → List Move) => let C := Role.chain :: .adv :: C; let v := fun a => views (runL [(1, World.init (fb q T) {})] (s a)) C
    (tv (v 0) (v 1), (((items (ideal (fb q T) 2 (s 0)) C).zip (items (ideal (fb q T) 2 (s 1)) C)).filter fun (a, b) => a.2.2 != b.2.2).map (·.1.1))
  let two := fun d => fundL ++ [.issue 2 s0 1, .issue 4 s0 1, e 0 1000, .mine [6], .idle d, .sync 1 s0, e 1 1001, .mine [7], .sync 1 s0]
  IO.println s!"pairs (distance, items that differ). age of the link at svc: {pr {} [.svc] fun a => two 4 ++ [e a 1002]}; idle past x, chain: {pr { life := 2 } [] fun a => two 4 ++ [e a 1002, .mine [8]]}"
  IO.println s!"unsynced, chain: {pr {} [] fun a => two 0 ++ [e 0 1002, .mine [8], e a 1006, .mine [9]]}; two hops or two links, reads: {pr {} [.reads] fun a => fundL ++ [.issue 2 s0 1, .issue 2 s0 1, e 0 1000, e 1 1001, .mine [6, 7], .sync 1 s0, .sync 2 s0, e 0 1002, .mine [8], .sync 1 s0, e a 1006, .mine [9], .sync 2 s0]}"
  IO.println s!"vmin, chain: {pr { vmin := 4 } [] fun a => fundL ++ [.issue 2 s0 1, .pay 1 s0 [(0, 3 + a, 0)] [1000], .mine [6], .sync 1 s0, e 0 1001, .mine [7]]}; links out, reads: {pr {} [.reads] fun a => two 0 ++ [.issue 4 s0 3, .pay 3 s0 [(2, 5, 0)] [1003], .mine [8], .sync 3 s0, .pay 3 s0 [(2, 5, 0)] [1004], .mine [9], .sync 3 s0, .idle 1, .sync (1 + 2 * a) s0]}"
  let jb := fun a => two 0 ++ [e 0 1002, .mine [8], .idle 4, .sync 1 s0, e a 1007, .mine [9], .job 8]
  IO.println s!"a job follows the link: FB {pr {} [.pool] jb}, statnk {pr { mu := ["statnk"] } [.pool] jb}"
  let cross := fun (q : FeeParams) => [2, 4].map fun y => ((((World.init (fb q T) {}).steps [.idle 1, .issue 2 s0 0, .issue y s0 0, .sim 0 none false [(1, 5, 0)] [] 40]).bind fun w =>
    let f := w.sims.head!.1.eff; let k := fun a => nth (nth (str q w a) 1) 1; let e := nth (nth f.memo 3) 0; let A := (labels f).getLastD nil0
    w.steps [.file { f with memo := subst (nth e 1) (mask (H "fb.j" [k 0, nn A 1]) (nth (nth (str q w 1) 1) 0)) (subst (nth e 0) (tau (k 0) (nu q A 1)) f.memo) } ⟨w.ht, 1⟩, .mine [0], .sync y s0]).flat 1).map fun (_, w) => (w.top.vs.length, (World.lastRec w y).got.length)
  IO.println s!"tag of one address, box of another (one wallet | two): FB {cross {}}, nocls {cross { mu := ["nocls"] }}"
  IO.println s!"blind thin copies, then a new press: {fin (pre1 0 ++ [e 0 1001, .pay 1 (some 2) [(0, 5, 0)] [1002], .mine [5, 6], .sync 1 s0, e 0 1002, .mine [7]])}"
  let one := fun (ms : List Move) (k : World P → List Move) => ((((World.init P {}).steps ms).bind fun w => w.steps (k w)).flat 1).map (·.2)
  IO.println s!"windows read of 4 after a place past n: {(one (pre0 ++ [.give 0, .sim 0 none false [(0, 5, 0)] [] 40]) fun w => let f := w.sims.head!.1.eff; let z := nth (nth (nth f.memo 3) 0) 2; [.file { f with memo := subst z (mask z.a.head! (fix 2 (num 7))) f.memo } ⟨w.ht, 1⟩, .mine [4], .idle 1, .sync 2 s0]).map fun w => (w.snap 2 s0).st.digs.length}"
  IO.println s!"a restored, synced issuer repeats a paid class: {(one (pre1 0 ++ [.sync 2 none, .issue 2 s0 0]) fun _ => []).map fun w => nth (nth w.addrs[0]!.a.str 1) 1 == nth (nth w.addrs[1]!.a.str 1) 1}"
  IO.println s!"thin again after a dropped form: {(one (pre1 0 ++ [e 0 1001, .idle 12, .sync 1 s0, e 0 1002]) fun _ => []).map fun w => nth w.apprs.back!.d.ev 2 != nil0}"
  IO.println s!"a baton alone, asked: {(one (pre0 ++ [.pay 1 s0 [(0, 5, 0)] [1000] 0 { cold := true }, .prove s0 4 0, .mine [4], .sync 1 s0]) fun _ => []).map fun w => GameTraces.nm (w.anySend 1 s0 [] [(w.lastRec 1).live.findIdx (·.note.v == 2)] 0)}"
  let base := pre2 0 ++ [.issue 0 s0 3, .pay 3 s0 [(1, 2, 0)] [999], .mine [6], .sync 3 s0, .sync 2 s0]
  let bits := fun (ms : List Move) => (((World.init P { E := 64 }).steps (base ++ ms ++ [.sync 2 s0])).flat 1).map fun ((_, w) : Float × World P) => let r := w.sess.back!.2.2; ((r.flatten.map Q.bits).sum, r.length, w.top.vs.length)
  IO.println s!"bits, rounds, mined: idle {bits [.idle 4]}; 4 foreign thin {bits ((List.range 4).flatMap fun i => [.pay 3 s0 [(1, 2, 0)] [999], .mine [7 + i], .sync 3 s0])}; 4 foreign fat {bits ((List.range 4).flatMap fun i => [.issue 0 s0 3, .pay 3 s0 [(2 + i, 2, 0)] [999], .mine [7 + i], .sync 3 s0])}; 4 own thin {bits ((List.range 4).flatMap fun i => [.pay 1 s0 [(0, 2, 0)] [999], .mine [7 + i], .sync 1 s0])}"
end Pay.DirectedTraces
