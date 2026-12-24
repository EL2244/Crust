import tools.PoolAdvice
import tools.FrameAdvice
import tools.Setting
/-! The two programs on a folder DIR, for any variant: exportParts writes the parts of the circuits, and check runs the two mechanical checks, recAll and svOk. DIR holds the block file k, the registry key, and for each id the circuit c.ID with its advice a.ID and t.ID. -/
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open CompiledCircuits CompiledCircuits.DerivationTables LedgerRules.BackendDecider RecursiveGate
namespace Tools
/-- the files and their advice -/
structure Files where
  z : DerivationTables.Fs
  ct : Nat → CarryBlocks.Ct
  a : Nat → RecursiveVerifier.NodeText.S → GenericNodeText.AdC
  sv : AdQ
  key : LedgerRules.ChainCircuits.W4
def byId {α} (d : α) (l : List (Nat × α)) (i : Nat) : α := (l.lookup i).getD d
def load [Shp] (c : CompiledCircuits.Cfg) (dir : String) : IO Files := do
  let rd := fun (x : String) => IO.FS.readBinFile s!"{dir}/{x}"
  let b := byId .empty (← ids.mapM fun i => do pure (i, ← rd s!"c.{i}")); let a0 ← readAdv dir 0; let a := byId a0 (← ids.mapM fun i => do pure (i, ← readAdv dir i))
  let ts ← ids.mapM (fun i => do pure (i, readTrace (DerivationTables.wide i) (← rd s!"t.{i}")))
  let t := byId (readTrace false .empty) ts
  let f := ts.map fun (i, x) => (i, Task.spawn fun _ => frameAd x (frameStm c i)); let v := ts.map fun (i, x) => (i, Task.spawn fun _ => if kids i = [] ∨ (shape 5)[3]! < 2 then noAd.2 else textLay x (textOf i))
  let ct := [16, 17, 18].map fun i => (i, Task.spawn fun _ => CarryBlocks.ctAdv (b i)); let ct := byId {} (ct.map fun x => (x.1, x.2.get))
  let f := byId noAd (f.map fun x => (x.1, x.2.get)); let v := byId noAd.2 (v.map fun x => (x.1, x.2.get))
  pure ⟨⟨← rd "k", b, adP a f v fun i => (t i).xb, adC a⟩, fun i j => (ct i)[j]?, fun i => genericAd (t i), (a 3).inner, of4 (words (← rd "key"))⟩
def run [S : Shp] (c : CompiledCircuits.Cfg) (dir : String) : IO UInt32 := do
  let x ← load c dir
  let s := Task.spawn (prio := .dedicated) fun _ => svOk c x.z x.sv
  let r := recP c x.z x.ct x.a x.key
  IO.println s!"recAll {r}"; IO.println s!"svOk {s.get}"
  if !r then
    IO.println s!"key {keyOk x.z.k x.z.b x.key}, Lean's key {regKeyWide x.z.k (DerivationTables.reg x.z.b)}"
    let g := gtH c x.z x.ct x.a x.key
    IO.println s!"relations and texts fail at {ids.filter fun i => !oneOk c x.z.b x.z.d (cacOk c x.z.b x.z.d.f x.z.e) i}, wide blocks {blkW x.z.k x.z.b x.z.d.xb x.ct}, ports kept {[16, 17, 18].all (kept x.z)}"
    IO.println s!"registry {okR g.key g.k g.S g.kids}, files fail at {(g.S.filter fun s => !fileOk g.k (wW g.k) s).map (·.id)}, block file {blkF g.k}, nodes fail at {ids.filter fun i => !g.one g.R i}, roots {RootCheck.rootB x.key x.z.k (DerivationTables.reg x.z.b) 65 11 7}"
  pure (if r && s.get then 0 else 1)
/-- DIR -/
def check (args : List String) : IO UInt32 := do let (c, S) ← setting args.head!; run (S := S) c args.head!
/-- DIR [ID..]: writes DIR/p.ID, the parts of each circuit as op lists, and DIR/tag1032, the chaining value from which the trapdoor's target is derived -/
def exportParts (a : List String) : IO Unit := do
  let (c, S) ← setting a.head!
  IO.FS.writeBinFile s!"{a.head!}/tag1032" (puts .empty ((ws4 (LedgerRules.ChainCircuits.tagCv c.nt c.chid 1032)).toList.map (·.toNat)))
  for i in (if a.length > 1 then a.tail.map String.toNat! else ids) do
    let l := parts (S := S) c i
    if l.any fun p => p.ports.length ≠ p.stm.port.length then throw (IO.userError s!"id {i}: wrong number of ports")
    IO.FS.writeBinFile s!"{a.head!}/p.{i}" (putParts l)
end Tools
