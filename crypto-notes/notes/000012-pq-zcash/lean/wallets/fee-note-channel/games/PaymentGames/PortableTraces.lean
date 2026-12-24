import PaymentGames.AttackSuite
import PaymentGames.RandomMoves
/-! Traces generic in the protocol. They close EVERY copy. -/
namespace Pay.GameTraces
def playAll (P : Proto T) : List Step → World P → Val
  | [], w => safeAt w
  | s :: r, w => match s P w with
    | [] => playAll P r w
    | [[.note n]] => playAll P r { w with cfg := { w.cfg with birth := n } }      -- the user enters another birthday
    | l => sup l fun ms => (w.steps ms).val (playAll P r)
def fakeTip (w : World P) : Option Nat := some (w.blks.size - 1)
/-- version v shown in a fake tip block instead of its own -/
def moved (p v : Nat) (u : Option Nat := none) : Step := fun _ w => [none, n0].map fun k => [.sync p k { tip := fakeTip w, drop := [v], add := [u.getD v] }]
/-- version v re-dated: one pair is taken from A's own draft on the same address -/
def redate (v : Nat) : Step := fun P w => match w.sims with
  | (d, u) :: _ => let y := publish P w.cfg.E d.eff { u with anchor := w.ht + 1 }; let x := w.vers[v]!.x
    (List.range x.pairs.length).flatMap fun i => y.pairs.map fun q => [.forge { x with epoch := y.epoch, pairs := x.pairs.set i q }, .fake [w.vers.size]]
  | _ => []
def more : List (String × Nat × List Step) := [
  ("deposit moved to a fake tip", 2, [mv [.idle 1, .pay 1 n0 [] [] 40, .mine [0], .idle 6, .sync 1 n0, .fake [0]], moved 1 0, mv [.pay 1 (some 1) [] [999], .mine [1]]]),
  ("receipt moved to a fake tip", 2, p1 ++ [ep 3, mv [.sync 2 n0, .fake [4]], moved 2 4, mv [.pay 2 (some 1) [] [999], .mine [5], .sync 1 n0], pay 1 0, mineLast]),
  ("own spend moved to a fake tip", 2, p1 ++ [ep 3, mv [.sync 1 n0, .fake [4]], moved 1 4, mv [.pay 1 (some 1) [(0, 11, 0)] [1004], .mine [5]]]),
  ("first contact re-dated on a fake tip", 2, p1 ++ [mv [.give 0, .sim 0 none false [(0, 11, 0)] [] 40 { drop := [4] }, .pay 2 n0 [] [999], .mine [5]], fun _ _ => [3, 4, 5, 6].map fun n => [.idle n, .sync 2 n0],
     redate 4, moved 2 4 (some 6), mv [.pay 2 (some 1) [] [999], .mine [7]]]),
  ("more records than flight on one link", 4, p1 ++ [fun P _ => [[.pay 1 n0 ((List.range (min P.flight 6 + 1)).map (0, · + 1, 0)) [1001]]]]),
  ("second record beside an opening", 4, p0 ++ [mv [.pay 1 n0 [(0, 1, 0), (0, 2, 0)] [1001]]]),
  ("lock burnt under a held first contact", 8, p0 ++ [mv [.give 0], pay 1 0, mv [.pay 0 n0 [(0, 5, 0)] [] 40, .mine [5], .sync 1 n0], fun _ _ => [[], [.prove n0 4], [.idle 9]]]),
  ("cancel above the anchor is orphaned", 8, [lagv fun l => fund.take 5 ++ [.idle (l + 2), .sync 1 n0, .issue 2 n0 1, .pay 1 n0 [(0, 5, 0)] [1000], .pay 1 n0 [] [1000], .mine [5], .sync 1 n0,
     .pay 1 n0 [(0, 5, 0)] [1001], .mine [4, 6] 1]]),
  ("late birthday corrected, cache kept", 2, p1 ++ [ep 2, fun _ w => [[.note (w.ht - 1)]], mv [.sync 2 none], mv [.note 0], mv [.sync 1 n0], pay 1 0, mineLast, mv [.sync 2 n0]]),
  ("coin spent before the birthday", 2, [mv [.idle 1, .pay 1 none [] [] 40, .mine [0], .idle 3], mv [.note 4], mv [.sync 1 none, .issue 2 n0 1, .idle 3, .sync 1 n0,
     .pay 1 n0 [(0, 5, 0)] [] 40, .mine [1], .idle 6, .sync 1 n0]]),
  ("own later first contact, old one re-proved", 2, p0 ++ [pay 1 0, ep 2, mv [.sync 1 n0], pay 1 0, mineLast, fun _ _ => [[.prove n0 4], [.prove none 4], [.job 4]], again 4, mineAll]),
  ("follow-up pressed on a dropped opening", 2, p0 ++ [pay 1 0, pay 1 0, eps [1, 2, 4], mv [.sync 1 n0], pay 1 0, mineLast, again 5, mineAll]),
  ("two records held on one link", 4, p1 ++ [mv [.pay 1 n0 [(0, 1, 0), (0, 2, 0)] [1001]]]),
  ("the coin list omits a coin once", 2, [mv [.idle 1, .pay 1 n0 [] [] 40, .mine [0], .idle 5, .sync 1 n0], fun _ _ => [none, n0].flatMap fun k => [some "#coins", none].map fun o =>
     [.sync 1 k { drop := [0], only := o }], mv [.pay 1 (some 1) [] [999], .mine [1]]]),
  ("two cold presses on a new address", 8, p0 ++ [fun _ _ => [0, 2, 9].map fun d => [.pay 1 n0 [(0, 5, 0)] [1000] 0 { cold := true }, .idle d, .sync 1 n0, .pay 1 n0 [(0, 6, 0)] [1001] 0 { cold := true }],
     fun _ _ => [[.prove n0 4, .prove n0 5], [.prove n0 5, .prove n0 4], [.prove n0 4, .mine [4] 1000, .sync 1 n0, .prove n0 5], [.prove n0 4, .mine [4], .sync 1 n0, .prove n0 5]]]),
  ("held first contact at every height and age", 2, [mv fund, fun _ _ => (List.range 4).map fun n => [Move.idle n, .sync 1 n0, .issue 2 n0 1, .pay 1 n0 [(0, 5, 0)] [1000]], fun _ _ => (List.range 7).map fun n => [Move.idle n]]),
  ("cold presses funded by a transparent coin, another proof between", 8, p0 ++ [mv [.pay 1 n0 [(0, 5, 0)] [] 40 { cold := true }], fun _ _ => [[Move.pay 1 n0 [] [] 40], [Move.pay 1 n0 [] [1002]]],
       mv [.pay 1 n0 [(0, 6, 0)] [] 40 { cold := true }], fun _ _ => [[Move.prove n0 4, .prove n0 6], [.prove n0 4, .mine [4, 5] 1000, .sync 1 n0, .prove n0 6], [.prove n0 6, .mine [4, 5] 1000, .sync 1 n0, .prove n0 4]]]),
  ("a draft replaced on the same inputs", 8, p0 ++ [mv [.issue 4 n0 1, .pay 1 n0 [(0, 5, 0)] [1000] 0 { cold := true }, .pay 1 n0 [(1, 5, 0)] [1000], .pay 1 n0 [(0, 6, 0)] [1001] 0 { cold := true }],
     fun _ _ => [[Move.prove n0 4, .mine [5] 1000, .sync 1 n0, .prove n0 6], [.prove n0 6, .prove n0 4, .mine [5, 6]], [.prove n0 4, .prove n0 6, .mine [5, 6]]]]),
  ("cross wait of batches", 4, [mv (fund ++ [.idle 6, .sync 1 n0, .issue 2 n0 1, .issue 3 n0 1, .build 1 n0 [(0, 3, 0)] [1002], .idle 1, .pay 1 n0 [(0, 3, 0), (1, 4, 0)] [1000],
     .mine [4], .idle 3, .sync 1 n0, .pay 1 n0 [(0, 3, 0), (1, 4, 0)] [1001]])]),
  ("cold presses at every height and gap", 2, [mv fund, fun _ _ => (List.range 3).map fun n => [Move.idle n, .sync 1 n0, .issue 2 n0 1, .pay 1 n0 [(0, 5, 0)] [1000] 0 { cold := true }],
     fun _ _ => (List.range 5).map fun n => [Move.idle n, .sync 1 n0, .pay 1 n0 [(0, 6, 0)] [1001] 0 { cold := true }, .prove n0 4, .mine [4] 1000, .sync 1 n0, .prove n0 5]]),
  ("a spent note is offered after a Sync at an old tip", 4, p1 ++ [fun _ _ => [1, 3, 9].map fun n => [Move.idle n, .sync 1 n0, .sync 1 none { tip := some 1 }, .pay 1 n0 [(0, 5, 0)] [1002]],
     fun _ _ => [[], [Move.pay 1 n0 [(0, 5, 0)] [1000]], [Move.pay 1 n0 [(0, 5, 0)] [1001]]]]),
  ("thin plan behind a voided batch", 8, [mv (pre0 ++ [.issue 4 n0 1, .pay 1 n0 [(1, 5, 0), (0, 6, 0)] [1000], .give 1, .pay 0 none [(1, 0, 0)] [] 9, .mine [5] 1000, .sync 1 n0, .pay 1 n0 [(0, 7, 0)] [1001]])]),
  ("thin plan behind a dead opening", 2, p0 ++ [mv [.pay 1 n0 [(0, 5, 0)] [1000]], fun _ _ => (List.range 7).map fun n => [Move.idle n, .sync 1 n0, .pay 1 n0 [(0, 6, 0)] [1001]]]),
  ("life: issued at every height of an era, paid at every age below life", 2, [mv fund, fun _ _ => (List.range 9).map fun n => [.idle n, .issue 2 n0 1],
     fun P w => (List.range (2 * P.life * w.cfg.E / 2 + 1)).map fun n => [.idle n]])]
def morePairs (l : Nat) (tabs : List String) : List (String × Nat × Coal × (Nat → List Move)) :=
  let f := fundL ++ [.idle l] ++ syncAll; let ch : Coal := ⟨"chain", [], []⟩; let m := fun v => [Move.mine v, .idle l, .sync 1 s0]
  (tabs.flatMap fun o => [0, 4, 5].map fun d => (s!"gate: table {o} hides a mined bundle, an unrelated send follows {d} blocks on", 2, ch, fun a => f ++ [.issue 0 s0 1, .issue 2 s0 1, .issue 2 s0 3, py 1 0 0 5, .mine [6], .idle l] ++ syncAll ++
     [if a == 0 then py 1 1 1 5 else py 3 2 3 5, .mine [7], .idle (l + d), .pay 1 s0 [(0, 3, 0)] [1002] 0 { drop := [7], only := some o }, .mine [8]])) ++
  (tabs.flatMap fun o => (none :: tabs.map some).map fun o2 => (s!"relink: table {o}, then {o2}, hides the openings", 8, ⟨"reads+pool", [.reads, .pool], []⟩, fun a => f ++ [.issue 2 s0 1, .issue 4 s0 1, py 1 0 0, py 1 1 1, .mine [6, 7], .idle l,
     .sync 1 s0 { drop := [6, 7], only := some o }, .pay 1 s0 [(a, 11, 0)] [1002] 0 { drop := [6, 7], only := o2 }])) ++ [
  ("draft to the same or another new address", 2, ch, fun a => f ++ [.issue 2 s0 1, .issue 4 s0 1, .build 1 s0 [(a, 5, 0)] [1000], py 1 0 1 5, .mine [6]]),
  ("expiry", 2, ch, fun a => f ++ [.issue 2 s0 1, .idle 12, .issue 4 s0 1, .sync 1 s0, py 1 a 0, .mine [6]]),
  ("second payer", 2, ch, fun a => f ++ [.issue 2 s0 1, .issue 4 s0 3, py 1 0 0] ++ m [6] ++ [.sync 3 s0, py 3 a 3, .mine [7]]),
  ("two spend jobs", 2, ⟨"payer+prover", [.pool], [.job 8, .job 9]⟩, fun a => let x := 2 + 2 * a; f ++ [.issue 2 s0 0, .issue x s0 0, .issue 1 s0 2, .issue 1 s0 x,
     .pay 0 s0 [(0, 20, 0)] [] 40, .pay 0 s0 [(1, 20, 0)] [] 40, .mine [6, 7], .idle l] ++ syncAll ++ [.pay 2 s0 [(2, 11, 0)] [2006], .pay x s0 [(3, 11, 0)] [2007], .mine [8, 9]]),
  ("follow-up one block after the opening", 8, ch, fun a => f ++ [.issue 2 s0 1, .issue 4 s0 1, py 1 1 0, .mine [6], .idle 2, .sync 1 s0, py 1 0 1, .mine [7], .sync 1 s0, py 1 a 2, .mine [8]]),
  ("burn, then refusal", 2, ch, fun a => f ++ [.issue 2 s0 1, .issue 4 s0 1, .give 0, .pay 0 s0 [(0, 11, 0)] [] 40, .mine [6], .idle l] ++ syncAll ++ [py 1 a 0, .mine [7]]),
  ("flight steps just mined", 8, ch, fun a => f ++ [.issue 2 s0 1, .issue 4 s0 1, py 1 1 0, py 1 0 1] ++ m [6, 7] ++ [.pay 1 s0 [(0, 11, 0)] [] 40, .pay 1 s0 [(0, 11, 0)] [] 40,
     .mine [8, 9], .sync 1 s0, py 1 a 2, .mine [10]]),
  ("age of an approval", 2, ch, fun a => f ++ [.issue 2 s0 1, py 1 0 0] ++ m [6] ++ [py 1 0 1, .idle 4, py 1 0 2, .idle 4, .prove s0 (7 + a), .mine [9]]),
  ("voided first contact", 2, ch, fun a => f ++ [.issue 2 s0 1, .issue 4 s0 1, py 1 0 0, .idle 4, py 1 a 1, .mine [7], .prove s0 6, .mine [8]]),
  ("batch past flight", 2, ch, fun a => f ++ [.issue 2 s0 1, .issue 4 s0 1, py 1 0 0, py 1 1 1] ++ m [6, 7] ++ [.pay 1 s0 [(0, 5, 0), (0, 6, 0), (a, 7, 0)] [1002], .mine [8]]),
  ("mined openings hidden from the payer", 2, ⟨"reads+pool", [.reads, .pool], []⟩, fun a => fundL ++ [.issue 2 s0 1, .issue 4 s0 1, py 1 0 0, py 1 1 1, .idle 1, .mine [6, 7], .idle 1,
     .sync 1 s0 { drop := [6, 7] }, .pay 1 s0 [(a, 11, 0)] [1002] 0 { drop := [6, 7] }, .sync 1 s0, py 1 a 2, .mine [9]]),
  ("zero value at the read server", 2, ⟨"reads", [.reads], []⟩, fun a => f ++ [.issue 2 s0 1, py 1 0 0] ++ m [6] ++ [.sync 2 s0, py 1 0 1 (5 * a), .mine [7], .idle l] ++ syncAll ++ [.idle 2] ++ syncAll),
  ("sweep at the read server", 2, ⟨"reads", [.reads], []⟩, fun a => f ++ [.issue 2 s0 1, py 1 0 0] ++ m [6] ++ [py 1 0 1 (37 - 7 * a), .prove s0 7 2, .mine [8], .idle l] ++ syncAll ++ [.idle 2] ++ syncAll),
  ("co-payee reads the order of a batch", 2, ⟨"co-payee", [.pool], []⟩, fun a => f ++ [.issue 0 s0 1, .issue 2 s0 1, .issue 4 s0 1, py 1 0 0, py 1 1 1] ++ m [6, 7] ++
     [.pay 1 s0 (if a == 0 then [(0, 5, 0), (1, 6, 0)] else [(1, 6, 0), (0, 5, 0)]) [1002], .mine [8]]),
  ("prover, age of the press", 2, ⟨"prover", [], [.job 7]⟩, fun a => f ++ [.issue 2 s0 1, py 1 0 0] ++ m [6] ++ [.idle (2 - 2 * a), py 1 0 1, .idle (2 * a), .prove s0 7, .mine [8]])]
/-- over the wallet's coins every order of the actions is equally likely, and the chain's view does not depend on it -/
def order (P : Proto T) : List String :=
  let base := pre1 P.lag ++ [.issue 4 n0 1]
  [([(0, 50, 0)], [1001, 1002]), ([(0, 5, 0), (1, 6, 0)], [1001]), ([(1, 5, 0)], [1001])].map fun (to, ins) =>
    let w := base.foldl (fun w m => (((w.step m).flat 1).head?.map (·.2)).getD w) (World.init P { E := max 2 (P.lag + 1) + P.L })
    let ws := (w.steps [.pay 1 n0 to ins, .mine [5]]).flat 1
    let m := to.length + ins.length
    let os := ws.map fun (p, w) => let f := w.apprs.back!.d.eff; (p, (if f.ord.isEmpty then List.range f.acts else f.ord).filter (· < f.ins.length + f.outs.length), (w.pat [.chain]).d)
    let ks := (os.map (·.2.1)).eraseDups
    let ps := ks.map fun k => ((os.filter (·.2.1 == k)).map (·.1)).foldl (· + ·) 0
    let n := ((List.range (ks.headD []).length).map (· + 1)).foldl (· * ·) 1
    let ok := ks.length == n && ps.all (fun p => Float.abs (p - 1 / n.toFloat) < 1e-6) && (os.map (·.2.2)).eraseDups.length == 1
    s!"{if ok then "pass" else "NOTE"} order, {m} asked actions: {ks.length} of {n} orders, chances {ps}, chain views {(os.map (·.2.2)).eraseDups.length}"
def portableSuite (D : Design) (only : List String := []) : IO Unit := do
  let P := D T
  for (n, t) in (more.filter fun x => only.isEmpty || only.any (x.1.startsWith ·)).map fun (n, E, tr) => (n, Task.spawn fun _ => playAll P tr (World.init P { E := max E (2 + P.L) })) do
    let v := t.get.filter fun x => !["note", "count: an address is drawn", "box"].any (x.1.startsWith ·)
    IO.println s!"{if verdict v then "pass" else "LOSS"} {n}: {nm v}"
    for (s, _, tr) in v.filter (!verdict [·]) do IO.println s!"    {s} :: {traceS tr}"
  let w0 : World P := (pre2 P.lag ++ [Move.idle 6, Move.sync 1 none]).foldl (fun (w : World P) m => (((w.step m).flat 1).head?.map (·.2)).getD w) (World.init P { E := 2 + P.L })
  let tabs := ((w0.sess.toList.flatMap (·.2.2.flatten)).map (·.db.name)).eraseDups.filter (· != "#reg") ++ ["#coins"]
  if only.isEmpty || only.contains "order" then for s in order P do IO.println s
  for (n, E, c, s) in (morePairs P.lag tabs).filter fun x => only.isEmpty || only.any (x.1.startsWith ·) do
    let E := max E (2 + P.L); let C := Role.chain :: .adv :: c.roles; let x := fun a => s a ++ c.fin
    let k := (((x 0).zip (x 1)).takeWhile fun (a, b) => a.str == b.str && !(a matches .pay _ _ (_ :: _) (1002 :: _) ..) && !(a matches .pay _ _ [(_, 0, _)] ..) && !(b matches .pay _ _ [(_, 30, _)] ..)).length
    let w0 := ((x 0).take k).foldl (fun ws m => ((runL ws [m]).take 1).map fun (_, w) => (1, w)) [(1, World.init P { E })]      -- one branch of the common prefix
    let d := tv (views (runL w0 ((x 0).drop k)) C) (views (runL w0 ((x 1).drop k)) C)
    let df := (((items (ideal P E (x 0)) C).zip (items (ideal P E (x 1)) C)).filter fun (a, b) => a.2.2 != b.2.2).map fun (a, _) => (a.1, a.2.1)
    let md := if calm P E (s 0) && calm P E (s 1) then 0 else 2
    let nmd := df.filter fun (i, _) => !barred i md && (tags c).any fun t => P.named.contains s!"{i}@{t}"
    IO.println s!"{if d ≤ 1e-9 then "pass" else if df.any (·.2 == 0) then "base" else if !nmd.isEmpty then "named" else "FAIL"} {n} @{c.name}: tv {d}, calm {md == 0}, items {df.map (·.1)}"
end Pay.GameTraces
