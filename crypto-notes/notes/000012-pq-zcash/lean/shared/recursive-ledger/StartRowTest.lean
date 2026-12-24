import WalletProgram.StandardPrimitives
/-! The host's test at start on the specified rows. -/
open WalletNet.PlanLaws
attribute [local instance] WalletNet.Standard.prims
def common : List String := ["C=4", "lgE=12", "L=0", "lag=511", "dI=25", "dH=32", "D=8", "win=2", "own=0", "two=0", "ts=1", "hd=13", "m=8", "K=1024",
  "lanes=2", "lane=bytes", "pay=st", "fin=100", "lg=8,10,56", "feem=10000", "dq=4"]
def main : IO Unit := do
  let b := common ++ ["prof=R", "r=16", "strs=32", "ccap=4095"]; let a := common ++ ["sp=1", "r=2", "tmax=16", "strs=2", "ccap=1024"]
  for (n, x) in [("recursive row", b), ("spread row", a), ("short epochs", "lgE=6" :: "dH=30" :: "lag=8" :: b)] do
    IO.println s!"{n}: startOk {startOk x x 0}, stdOk {stdOk x x 0}, stdA {stdA x x 0}"
