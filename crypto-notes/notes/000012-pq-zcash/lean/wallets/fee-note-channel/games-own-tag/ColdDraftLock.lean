import PaymentGames.WindowProtocol
import PaymentGames.GameScenes
open Pay
/-- a cold thin draft locks a baton; other software has spent two notes, so the baton is among the four notes that are tried; arguments: mutants (optional) -/
def main (a : List String) : IO Unit := do
  let p : FeeParams := { mu := a }
  for o in [[6, 5, 4], [4, 5, 6], [5, 6, 4]] do for t in [0, 1] do for i in [0, 1, 2] do
    let r := (World.init (fb p T) { E := 6 }).steps (fund ++ [.issue 2 s0 1, .alien 1 0, .issue 2 s0 1, .pay 1 s0 [(0, 5, 0)] [998], .pay 1 s0 [(1, 5, 0)] [998], .mine o, .sync 1 s0,
      .pay 1 s0 [(t, 5, 0)] [998] 0 { cold := true }, .alien 1 i, .mine [7]])
    IO.println s!"{o} {t} {i}: live {(r.flat 1).map fun ((_, w) : Float × World (fb p T)) => (w.lastRec 1).live.map fun (g : Credit T) => g.note.v} {GameTraces.nm (r.val safeAt)}"
