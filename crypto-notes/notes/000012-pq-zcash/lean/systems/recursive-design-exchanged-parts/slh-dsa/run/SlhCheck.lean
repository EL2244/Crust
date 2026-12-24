import tools.PoolAdvice
import tools.FrameAdvice
import tools.Setting
import LedgerRules.DefaultMemo
import SlhChain.GateChain
/-! SlhCheck DIR [ID..]: runs the mechanical check of the registry with SLH-DSA, stAll on a table of one branch, at the test parameters. DIR holds the block file k, the key, the region file c.0 with its advice a.0, and for each id c.ID, a.ID and t.ID. With ids it lists missing constraints instead. -/
open Tools CompiledCircuits CompiledCircuits.SlhRegistry LedgerRules.BackendDecider RecursiveGate
def byId {α} (d : α) (l : List (Nat × α)) (i : Nat) : α := (l.lookup i).getD d
def frameS (c : CompiledCircuits.Cfg) (i : Nat) : Stm := if i = 14 then FrameRows.plS 14#64 FrameRows.kA else if SlhRegistry.wide i then FrameRows.stmW (fr c i) (kn i) else if i < 5 then FrameRows.stm (fr c i) else FrameRows.stmK (fr c i) (kn i)
/-- a header of ten words has a second call that may hold no variable alone: it follows the first -/
def frameA (t : Tools.Trace) (s : Stm) : Prog × Lay := Id.run do
  let (p, L) := frameAd t s; let pos := Std.HashMap.ofList t.calls.toList.zipIdx; let mut m : Std.HashMap Nat Nat := {}
  for h : r in [0:p.ops.size] do match p.ops[r] with
    | .app (.call 64 17 _) a => if let .out _ _ := p.ops[a.getD 1 0]! then pure () else if L.blk r = 0 then m := m.insert r t.calls[0]!
    | .app (.call 16 26 _) a => if let .out _ q := p.ops[a.getD 1 0]! then m := m.insert r t.calls[pos.getD (m.getD q (L.blk q)) 0 + 1]!
    | _ => pure ()
  let m' := m; pure (p, { L with blk := fun r => m'.getD r (L.blk r) })
def norm (l : SlhRows.Lk) : List (Nat × Nat) := ((l.foldr SlhRows.insK []).filter (·.2 != 0#64)).map fun e => (e.1, e.2.toNat)
/-- the reading of sl -/
def envOf (y a : ByteArray) : SlhRows.Env × (Nat → Nat) := let l := ((many (many word)).run a |>.run 0).1; let g := fun i => l.getD i #[]
  let two := fun (v : Array Nat) => (List.range (v.size / 2)).map fun i => (v[2 * i]!, v[2 * i + 1]!)
  let lin := (glueC y).lin.toArray; let m : Std.HashMap (List (Nat × Nat)) Nat := (Array.range (3 * lin.size)).foldl (fun m i => m.insertIfNew (norm (SlhRows.cmp (i % 3) lin[i / 3]!)) i) {}
  let inv := (g 5).zipIdx.foldl (fun v x => v.set! x.1 x.2) (Array.replicate (g 5).size 0); let n := 3 * lin.size; let ps := g 0; let aux := g 3; let ord := g 5; let so := g 2
  (⟨[], #[], #[], 168, ⟨(ps.getD · 0), two (g 1)⟩, fun x => m.getD (norm x) n, (aux.getD · 0), 0, two (g 4), (ord.getD · 0), (inv.getD · 0),
    (l.extract 6).toList.map fun v => (List.range (v.size / 3)).map fun i => (v[3 * i]!, v[3 * i + 1]!, v[3 * i + 2]!), 1023, 28⟩, (so.getD · 0))
def missing (T : Array RowChecker.Row) (cap : Nat) (p : Prog) (L : Lay) : Nat × List String := let i := index T
  (p.run L cap (fun (s : Nat × List String) q => let r := toRow q; if i.contains r then s else
    let f := fun (l : TowerField.Lc) => toString (l.map fun e => (e.1 / 256, e.1 % 256, e.2.c0.toNat)); (s.1 + 1, if s.1 < 3 then s.2 ++ [s!"{r.ps.map fun x => (f x.1, f x.2)} = {f r.c}"] else s.2)) (0, [])).s
section
open LedgerRules LedgerRules.ChainCircuits CompiledCircuits.Cfg
instance {α β} [Inhabited α] : Inhabited (α ⊕ β) := ⟨.inl default⟩
deriving instance Inhabited for Lay, Prog, CompiledCircuits.Adv, AdTop, HiddenVerifierText.Map, TowerProofs.SliceQuantum.AdF, TowerProofs.SlotProgramsModel.Adv, TowerProofs.LvC, TowerProofs.SliceQuantum.AdL, TowerProofs.ByteImages.AdI, TowerProofs.ByteImages.ListProofImage.Ad
/-- The table's test reads only the sizes of a memo format. -/
def memo : PS W4 := ⟨2, 49, 8, 2, fun _ => [], fun _ => true, fun _ x => ([], x), fun _ _ => .z, fun x _ => x, fun _ => 0, fun _ _ => true⟩
def row (c : CompiledCircuits.Cfg) (key : W4) : Ln3 Unit Unit Unit := (0, ⟨c, ⟨key.a.toBitVec, key.b.toBitVec, key.c.toBitVec, key.d.toBitVec⟩, 4095, .empty, default, default, default, fun _ => default, id⟩, default, fun _ => default)
def whole (c : CompiledCircuits.Cfg) (z : SlhRegistry.Fs) (ct : Nat → CarryBlocks.Ct) (sv : DerivationTables.AdQ) (ad : Nat → RecursiveVerifier.NodeText.S → _root_.GenericNodeText.AdC) (key : W4) (tmax : Nat) : Bool := let g := gtS c z ct ad key
  stAll (row c key) [] (fun _ => RootCheck.rgy key g.k g.S 65 11) (fun _ => ⟨.recSig, tmax, false, false, [(vsDf memo, true)]⟩) (ps1 memo) 8 1024 {} (fun _ => .inr (shpSlh, z)) (fun _ => ct) (fun _ => sv) fun _ => ad
end
def main (args : List String) : IO UInt32 := do
  let dir := args.head!; let c := testCfg; let rd := fun (x : String) => IO.FS.readBinFile s!"{dir}/{x}"
  let b := byId .empty (← (0 :: ids).mapM fun i => do pure (i, ← rd s!"c.{i}")); let a0 ← readAdv dir 99; let a := byId a0 (← ids.mapM fun i => do pure (i, ← readAdv dir i))
  let ts ← ids.mapM (fun i => do pure (i, readTrace (SlhRegistry.wide i) (← rd s!"t.{i}")))
  let t := byId (readTrace false .empty) ts; let some' := if args.length > 1 then args.tail.map String.toNat! else ids
  let f := some'.map fun i => (i, Task.spawn fun _ => frameA (t i) (frameS c i))
  let v := some'.map fun i => (i, Task.spawn fun _ => if kids i = [] ∨ i ∈ [8, 9, 11, 13] then noAd.2 else textLay (t i) (if i < 5 then WideChildrenModel.build (nd i) else txB i))
  let ct := ([16, 17, 18].filter (· ∈ some')).map fun i => (i, Task.spawn fun _ => CarryBlocks.ctAdv (b i)); let ct := byId {} (ct.map fun x => (x.1, x.2.get))
  let f := byId noAd (f.map fun x => (x.1, x.2.get)); let v := byId noAd.2 (v.map fun x => (x.1, x.2.get))
  let d := adP a f v fun i => (t i).xb; let e := adC a; let (sl, so) := envOf (b 14) (← rd "a.0"); let q := fun (x : DerivationTables.AdQ) => (⟨x.p, x.gh, x.he, x.hm⟩ : AdQ)
  let z : SlhRegistry.Fs := ⟨← rd "k", b, ⟨f, d.a, sl, so, q d.q, d.j, v, d.xb, d.k1, d.k2, d.part⟩, ⟨e.g, e.op, e.fi, e.ds, e.es, q e.h, e.j⟩⟩
  let key := of4 (words (← rd "key")); let ct := fun i j => (ct i)[j]?; let g := gtS c z ct (fun i => genericAd (t i)) key
  if args.length > 1 then
    let R := g.R
    for i in some' do
      let T := (tableC (b i)).map (g.rn R i); let y := GenericNodeText.txt tv R g.X i; let u := genericAd (t i) y.2
      let p := u.prog (GenericNodeText.stmS y.2 (y.1.1.l ++ [FrameRows.v 0, FrameRows.v 1, cs 0]) (GenericNodeText.ports y.1.2)) (t i).ports
      IO.println s!"{i}: shape {shOk b i}, frame {missing T (cap i) (f i).1 (f i).2}, first text {txOk b z.d i}, second text {missing T (cap i) p.1 (u.lay p.2)}, node {g.one R i}, all {oneOk c b z.d (cacOk c b f z.e) i}"
      if i = 14 then IO.println s!"region {SlhRows.wf (b 0)} {(SlhRows.region sl.lay (SlhRows.rowsOf (b 0) so)).isSome}"
    return 0
  let r := [16, 17].map fun n => Task.spawn (prio := .dedicated) fun _ => whole c z ct (a 3).inner (fun i => genericAd (t i)) key n
  IO.println s!"stAll {r[0]!.get}"; IO.println s!"with a threshold above the seats: {r[1]!.get}"
  pure (if r[0]!.get then 0 else 1)
