import PaymentGames.TwoMemo
open Pay
/-- One note under two memos, in the own-tag format and with one of its checks switched off. Without the tag the change is lost again. -/
def main : IO Unit := do
  IO.println (tm (fb {} T))
  for m in ["notag", "noblank", "noown"] do IO.println s!"{m}: {tm (fb { mu := [m] } T)}"
