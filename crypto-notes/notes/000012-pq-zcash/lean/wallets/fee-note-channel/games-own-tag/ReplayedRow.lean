import PaymentGames.WindowProtocol
import PaymentGames.GameScenes
open Pay
/-- queries (table, count) of wallet 1's last session when the list alone shows version v again, or early -/
def rd (p : FeeParams) (ms : List Move) : String := toString ((((World.init (fb p T) { E := 64 }).steps ms).flat 1).map fun ((_, w) : Float × World (fb p T)) =>
  w.sess.back!.2.2.map fun (r : List Q) => let l : List String := r.map (fun (q : Q) => q.db.name); l.eraseDups.map fun n => (n, l.count n))
-- arguments: mutants (optional)
def main (a : List String) : IO Unit := do
  let p : FeeParams := { mu := a }
  let b := fundL ++ [.issue 2 s0 1, .issue 4 s0 3, .pay 1 s0 [(0, 5, 0)] [1000], .pay 3 s0 [(1, 5, 0)] [1003], .mine [6, 7], .sync 1 s0, .sync 3 s0]
  for v in [6, 7] do IO.println s!"echo of mined fat {v} (6 own): {rd p (b ++ [.idle 1, .sync 1 s0 { add := [v], only := some "lst" }])}"
  let c := b ++ [.pay 1 s0 [(0, 5, 0)] [1001], .pay 3 s0 [(1, 5, 0)] [1004], .idle 1]
  for v in [8, 9] do IO.println s!"word of a live baton {v} (8 own): {rd p (c ++ [.sync 1 s0 { add := [v], only := some "lst" }])}"
  for v in [8, 9] do IO.println s!"echo of mined thin {v} (8 own): {rd p (c ++ [.mine [8, 9], .sync 1 s0, .idle 1, .sync 1 s0 { add := [v], only := some "lst" }])}"
  let pr := fun (s : Nat → List Move) => let v := fun a => views (runL [(1, World.init (fb p T) {})] (s a)) [.chain, .adv, .pool]; tv (v 0) (v 1)
  IO.println s!"chain: merge of two or fat payment from one (n = 3): {pr fun a => fundL ++ [.issue 2 s0 1, if a == 0 then .pay 1 s0 [] [1000, 1001] else .pay 1 s0 [(0, 5, 0)] [1000], .mine [6]]}"
  let t := (World.init (fb p T) { E := 2 }).steps (pre0 ++ [.pay 1 s0 [(0, 5, 0)] [] 30, .pay 1 s0 [(0, 5, 0)] [] 30, .mine [4], .sync 1 s0, .mine [5]])
  IO.println s!"two fat payments from transparent coins, a Sync between: {GameTraces.nm (t.val safeAt)}"
