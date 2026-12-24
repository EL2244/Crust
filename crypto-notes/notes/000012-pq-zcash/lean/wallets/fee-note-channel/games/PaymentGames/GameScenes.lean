import PaymentGames.PortableTraces
/-! Four scenes of clashing payments: who is mined, what the loser can do next, what the games flag. -/
namespace Pay.GameTraces
def tally (l : List (Float × String)) : String := ", ".intercalate ((l.map (·.2)).eraseDups.map fun s => s!"{s} p={((l.filter (·.2 == s)).map (·.1)).foldl (· + ·) 0}")
def scene (P : Proto T) (n : String) (pre ms : List Move) (aps : List Nat) (fix : List (String × (World P → List Move))) (E := 2) : IO Unit := do
  let some (_, w0) := ((World.init P { E }).steps pre).flat 1 |>.head? | return
  let ws := (w0.steps ms).flat 1
  let got := fun (w : World P) => aps.filter fun a => w.mined.any (·.1.ap == a)
  let fl := fun (v : Val) => nm (v.filter fun x => !["note", "count: an address is drawn"].any (x.1.startsWith ·))
  IO.println s!"{n}: mined of {aps}: {tally (ws.map fun (p, w) => (p, toString (got w)))} | flags {fl ((w0.steps ms).val (·.assess true))}"
  let bad := (ws.filter fun (_, w) => (got w).length < aps.length).take 1 ++ ws.take 1
  for (f, g) in fix do
    if let some (_, w) := bad.head? then
      let t := w.steps (g w); let xs := t.flat 1
      let res := tally (((w.steps (g w).dropLast).flat 1).map fun (p, x) => (p, x.res.getD "ok"))
      IO.println s!"    {f}: call {res}; presses +{(xs.map fun (_, x) => x.apprs.size - w.apprs.size).eraseDups}; newly mined {tally (xs.map fun (p, x) => (p, toString (x.top.vs.length - w.top.vs.length)))} | flags {fl (t.val (·.assess true))}"
def scenes (D : Design) : IO Unit := do
  let P := D T; let l := P.lag; let all := Move.mine (List.range 30); let e := fun (k : Adv) => Move.pay 1 k [(0, 11, 0)] [] 40
  let loser := fun (aps : List Nat) (w : World P) => (aps.find? fun a => !w.mined.any (·.1.ap == a)).getD 0
  let re := fun aps => ("re-proof, no press", fun (w : World P) => [.sync 1 n0, .prove n0 (loser aps w), all])
  let nw := fun (to : List (Nat × Nat × Nat)) => fun (_ : World P) => [Move.sync 1 n0, .pay 1 n0 to [] 40, all]
  for k in [0, 1, 2, 3] do
    scene P s!"1 two blind copies, thin, {k} versions known to both held" (pre1 l ++ rep k [e n0]) [e n0, e (some 2), .mine [5 + k, 6 + k]] [5 + k, 6 + k] (if k == 0 then [re [5, 6]] else []) 8
  scene P "1' a blind copy against 3 versions of the other" (pre1 l) [e n0, e n0, e n0, e (some 6), all] [5, 6, 7, 8] [] 8
  scene P "2 two blind copies, fat" pre0 [e n0, e (some 2), all] [4, 5] [re [4, 5], ("new press, same address", nw [(0, 11, 0)])] 8
  scene P "3 holder pays 0 under a pending batch (paid link + first contact)" (pre1 l ++ [.issue 4 n0 1, .give 1]) [.pay 1 n0 [(0, 5, 0), (1, 6, 0)] [1001], .pay 0 none [(1, 0, 0)] [] 9, .mine [6, 5]] [5]
    [re [5], ("new press, same batch", nw [(0, 5, 0), (1, 6, 0)]), ("new press, paid link only", nw [(0, 5, 0)]),
     ("new address, new press", fun _ => [.issue 4 n0 1, .sync 1 n0, .pay 1 n0 [(0, 5, 0), (2, 6, 0)] [1001], all])] 8
  scene P "4 thin dropped, three epochs on" (pre1 l) [e n0, .idle 6] [5] [re [5], ("new press", nw [(0, 11, 0)]),
    ("new press mined, then the old approval", fun _ => [.sync 1 n0, e n0, all, .sync 1 n0, .prove n0 5, all]), ("re-proof nine epochs on", fun _ => [.idle 12, .sync 1 n0, .prove n0 5, all])]
  scene P "4' fat dropped, three epochs on" pre0 [e n0, .idle 6] [4] [re [4], ("new press", nw [(0, 11, 0)]),
    ("new press mined, then the old approval", fun _ => [.sync 1 n0, e n0, all, .sync 1 n0, .prove n0 4, all])]
end Pay.GameTraces
