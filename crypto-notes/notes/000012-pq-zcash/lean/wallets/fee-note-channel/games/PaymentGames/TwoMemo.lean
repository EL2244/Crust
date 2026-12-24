import PaymentGames.GameScenes
import PaymentGames.WindowProtocol
open Pay
def tm (P : Proto T) : String :=
  let t := ((World.init P {}).steps (pre0 ++ [.give 0, .sim 0 none false [(0, 20, 0)] [] 40])).bind fun w => let (d, u) := w.sims.head!
    w.steps [.file d.eff u, .file { d.eff with memo := nil0 } u, .mine [4], .sync 2 s0, .pay 2 s0 [] [999], .mine [5] 1, .prove s0 6, .mine [7]]
  s!"{(t.flat 1).map (·.2.top.vs.length)} {GameTraces.nm (t.val (·.assess true))}"
