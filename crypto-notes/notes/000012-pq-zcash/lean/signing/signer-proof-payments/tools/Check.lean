import tools.PartAdvice
import tools.FrameAdvice
/-! Check DIR: runs rowU, svOk and gateU, the tests that allU makes for each branch, at the test parameters. DIR holds the block file k, the registry key, and for each id the circuit c.ID with its advice a.ID and t.ID.
    Check DIR ID..: runs only the parts of these tests that read the files of the given ids. -/
open Tools CompiledCircuits CompiledCircuits.PaymentCircuits LedgerRules.BackendDecider RecursiveGate
def frameU (c : CompiledCircuits.Cfg) (i : Nat) : Stm := if wide i then FrameRows.stmW (fr c i) (kn i) else if i < 5 then FrameRows.stm (fr c i) else FrameRows.stmK (fr c i) (kn i)
def textU (i : Nat) : WideChildrenModel.B := if wide i ∨ i = 19 then WideChildrenModel.buildW (kind i) (nd i) else WideChildrenModel.build (nd i)
def byId {α} (d : α) (l : List (Nat × α)) (i : Nat) : α := (l.lookup i).getD d
def main (args : List String) : IO UInt32 := do
  let c := testCfg; let dir := args.head!; let only := args.tail.map String.toNat!; let some' := if only = [] then ids else only
  let rd := fun (x : String) => IO.FS.readBinFile s!"{dir}/{x}"
  let b := byId .empty (← ids.mapM fun i => do pure (i, ← rd s!"c.{i}")); let a0 ← readAdv dir 0; let a := byId a0 (← some'.mapM fun i => do pure (i, ← readAdv dir i))
  let ts ← some'.mapM (fun i => do pure (i, readTrace (wide i) (← rd s!"t.{i}")))
  let t := byId (readTrace false .empty) ts
  let f := ts.map fun (i, x) => (i, Task.spawn fun _ => frameAd x (frameU c i)); let v := ts.map fun (i, x) => (i, Task.spawn fun _ => if kids i = [] then noAd.2 else textLay x (textU i))
  let ct := ([16, 17, 18].filter some'.contains).map fun i => (i, Task.spawn fun _ => CarryBlocks.ctAdv (b i)); let ct := byId {} (ct.map fun x => (x.1, x.2.get))
  let f := byId noAd (f.map fun x => (x.1, x.2.get)); let v := byId noAd.2 (v.map fun x => (x.1, x.2.get))
  let z : PaymentCircuits.Fs := ⟨← rd "k", b, adP a f v fun i => (t i).xb, adC a⟩; let ct := fun i j => (ct i)[j]?; let ad := fun i => genericAd (t i)
  let key := of4 (words (← rd "key")); let k := LedgerRules.ChainCircuits.encW key; let g := Cfg.rgU ⟨k.a, k.b, k.c, k.d⟩
  if only = [] then
    let l := [("rowU", fun (_ : Unit) => rowU c z ct g), ("svOk", fun _ => svOk c z (a 3).inner), ("gateU", fun _ => NodeGate.gateU c z ct ad g)].map fun x => (x.1, Task.spawn (prio := .dedicated) x.2)
    for x in l do IO.println s!"{x.1} {x.2.get}"
    return if l.all (·.2.get) then 0 else 1
  let n := NodeGate.gtH c z ct ad key
  for i in only do IO.println s!"id {i}: frame {frOk c b z.d i}, children {txOk b z.d i}, relation {if i < 5 ∨ i = 10 then cacOk c b z.d.f z.e i else wide i || appOk c b z.d i}, Chk {rowsOk b z.d i}, node {n.one n.R i}"
  return 0
