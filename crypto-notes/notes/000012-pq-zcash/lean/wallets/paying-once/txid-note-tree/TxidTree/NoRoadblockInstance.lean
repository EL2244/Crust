import TxidTree.PendingNoRoadblock
import TxidTree.TypedPathLinkExamples
/-! On a toy hash, the hypotheses of OkT.noRoadblock hold for a bundle that is not on the chain. It is valid on a fork, and the chain carries a rival.
    At a word of a virtual action the conclusion can fail. -/
set_option maxRecDepth 100000
set_option synthInstance.maxSize 1000
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TxidNoteTree List Fam
/-- an anchor reads only the blocks below the bundle's height -/
theorem AnchT.fork {W} [DecidableEq W] {o : Ops W} {P Hs D dB} {p p' r : List (TB W)} {z : WB W} (t : z.t = r.length)
    (a : AnchT o P Hs D false dB (bsOf o (p' ++ r)) (viewsT o P dB (p' ++ r)) z) : AnchT o P Hs D false dB (bsOf o (p ++ r)) (viewsT o P dB (p ++ r)) z := fun k l => by
  obtain ⟨n, a1, _, a⟩ := a k l
  have e : ∀ {α : Type} (f : TB W → α) q, ((q ++ r).reverse.map f).take n = (r.reverse.map f).take n := fun f q => by
    rw [reverse_append, map_append, take_append_of_le_length (by simp; omega)]
  refine ⟨n, a1, by simp [viewsT]; omega, ?_⟩
  simp only [bsOf, viewsT, lvOf, map_map, e] at a ⊢; exact a
theorem virt_sh {W} [DecidableEq W] {o : Ops W} {P R G} {z : WB W} {y} : (sh R G z).virt o P y ↔ z.virt o P y := by
  have e : ∀ z : WB W, z.virt o P y ↔ ∃ a ∈ (z.aps o P).map er, a.isV o P = true ∧ (y = a.g.1 ∨ y = a.g.2) := fun z =>
    ⟨fun ⟨_, m, h⟩ => ⟨_, mem_map_of_mem m, h⟩, fun ⟨_, m, h⟩ => by obtain ⟨a, q, rfl⟩ := mem_map.1 m; exact ⟨a, q, h⟩⟩
  rw [e, e, aps_sh]
namespace Demo
/-- dep: the first deposit at another fee, at height 0; otherwise a withdrawal of the output that the chain spends at height 12 -/
def rival (dep : Bool) : Option Fm := let pk (j : Nat) := (key kitL 1 j).pk o1 P1
  if dep then (Scn.plan kitL {} 1 (pay kitL [] [(pk 1, 60), (pk 2, 30)] (-100) 10 (pk 0) 2)).bind fun p => proveT [] 1 p.1 4
  else storyT.bind fun s => proveT ch0.tail 1 s.2.2.2 0
def cut (dep : Bool) : Nat := if dep then 13 else 1
def chF (dep : Bool) : List (TB Nat) := [((rival dep).toList.map ([·.1]), [])] ++ ch0.drop (cut dep)
def wtF (dep : Bool) : WT Nat := fun t y k => (((rival dep).toList.lookup y).getD []).getD k (wtT t y k)
def runF (F : Fam o1 P1 H1) : List (TB Nat) → Option (List (Anc Nat) × ChainCircuits.St Nat (H1.S Nat))
  | [] => some ((Arch.init o1 P1 H1).ancs, genesis o1 P1 H1)
  | l :: r => (runF F r).bind fun a => (applyT o1 (F.at' r.length) (upH H1 (F.h r.length)) 2 1 a.2 l).toOption.map fun s => (a.1 ++ [newAnc o1 P1 H1 a.2 (viewT o1 P1 2 l) s.hs], s)
theorem runF_ok {F} : ∀ {ch a}, runF F ch = some a → ChainF F 2 (fun _ => 1) ch a.1 a.2
  | [], _, e => by cases e; exact .nil
  | l :: r, _, e => by
    obtain ⟨b, q, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨s, p, rfl⟩ := Option.map_eq_some_iff.1 e
    refine .cons (runF_ok q) ?_
    cases u : applyT o1 (F.at' r.length) (upH H1 (F.h r.length)) 2 1 b.2 l <;> rw [u] at p <;> cases p; rfl
def callsOf (F : Fam o1 P1 H1) (wt : WT Nat) (ch : List (TB Nat)) := clearF F 2 ch (((runF F ch).map (·.1)).getD []) ++
  (cellsU ch).flatMap fun (t, y, k) => cellCT 2 (F.N t).sc (lvOf o1 (bsOf o1 ch)) y k (wt t y k)
theorem okOf {F : Fam o1 P1 H1} {D wt ch} {lg : List (Nat × Nat)} (c : Cx o1 P1 D) (d : callsOf F wt ch ⊆ D) (nl : ∀ t h e r, ((F.at' t).vt.leaf (val o1) h e r).1 = false)
    (k : (runF F ch).isSome = true ∧ OneUse (ch.map (·.1)) ∧ (((mints ch).map (·.1)).Nodup ∧ ∀ m ∈ mints ch, m.2.2 ≤ P1.MAX ∧ m.1 < 2 ^ 256) ∧
      (cellsU ch).all fun (t, y, k) => let x := wt t y k
        cellOk o1 (F.at' t) (upH H1 (F.h t)) (F.Au t) 2 1 1 y k x && lg.contains (x.s.au, x.s.msg (val o1) (F.at' t) (y.1.spub o1 (F.at' t) k))) :
    OkT F (· ∈ lg) D false 2 (bsOf o1 ch) (viewsT o1 P1 2 ch) (mkT o1 P1 2 wt ch) (mkM o1 P1 ch) := by
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 k.1
  obtain ⟨d1, d2⟩ := append_subset.1 d; rw [e] at d1
  refine linkF (j1 := fun _ => 1) c (runF_ok e) d1 (fun l r ⟨p, e⟩ y my j lt => ?_) k.2.1 k.2.2.1 nl
  have m : (r.length, y, j) ∈ cellsU ch := by
    rw [← e]; clear e
    induction p with
    | nil => exact mem_append_right _ (mem_flatMap.2 ⟨y, my, mem_map_of_mem (mem_range.2 lt)⟩)
    | cons _ _ ih => exact mem_append_left _ ih
  have := all_eq_true.1 k.2.2.2 _ m; simp only [Bool.and_eq_true, contains_iff_mem] at this
  exact ⟨this.1, fun x q => d2 (mem_flatMap.2 ⟨_, m, q⟩), this.2⟩
abbrev F1 : Fam o1 P1 H1 := Fam.const box N1 kitL.ok
def DNR (dep : Bool) := callsOf F1 wtT ch0 ++ callsOf F1 (wtF dep) (chF dep)
def tN (dep : Bool) : BT Nat := if dep then eval% BT.of kitL (DNR true) else eval% BT.of kitL (DNR false)
abbrev Z0 := mkT o1 P1 2 wtT ch0
/-- All hypotheses hold for a bundle z whose body is not on the chain. The conclusion gives a mined y with the same coin (dep) or a common input. -/
theorem noRoadblockT_instance : ∀ dep, Cx o1 P1 (DNR dep) ∧ OkT F1 (· ∈ lgT) (DNR dep) false 2 (bsOf o1 ch0) (viewsT o1 P1 2 ch0) Z0 (mkM o1 P1 ch0) ∧
    ∃ z, (BOkT (F1.Au z.t) (F1.N z.t) (· ∈ lgT) (DNR dep) 2 z ∧ AnchT o1 P1 H1 (DNR dep) false 2 (bsOf o1 ch0) (viewsT o1 P1 2 ch0) z) ∧
      (∃ g ∈ z.b.pairs, ∃ d ∈ shown (acts (viewsT o1 P1 2 ch0)), (d.2 = g.1 ∨ d.2 = g.2) ∧ ∀ R G, ¬ F1.virt (sh R G z) d.2) ∧ z ∉ Z0 ∧
      ∃ y ∈ Z0, y.b ≠ z.b ∧ if dep then z.b.coin ≠ 0 ∧ y.b.coin = z.b.coin else ∃ n ∈ (F1.mv z).ins, n ∈ (F1.mv y).ins := fun dep => by
  have c : Cx o1 P1 (DNR dep) := ⟨BT.nc (k := kitL) (t := tN dep) (by cases dep <;> decide +kernel), kitL.num, kitL.ok⟩
  have H := okOf (lg := lgT) c (subset_append_left _ _) (fun _ _ _ _ => rfl) (by decide +kernel)
  have H' := okOf (lg := lgT) c (subset_append_right _ _) (fun _ _ _ _ => rfl) (by cases dep <;> decide +kernel)
  obtain ⟨z, mz, t, off, one, g, mg, d, md, e⟩ : ∃ z ∈ mkT o1 P1 2 (wtF dep) (chF dep), z.t = (ch0.drop (cut dep)).length ∧ (∀ y ∈ Z0, y.b ≠ z.b) ∧
    (if dep then (F1.mv z).ins = [] else z.b.coin = 0) ∧ ∃ g ∈ z.b.pairs, ∃ d ∈ shown (acts (viewsT o1 P1 2 ch0)), d.2 = g.1 := by cases dep <;> decide +kernel
  have b := (H'.body z mz).imp_right (AnchT.fork (p := ch0.take (cut dep)) t); rw [take_append_drop] at b
  have nv : ∀ R G, ¬ F1.virt (sh R G z) d.2 := fun _ _ => no_virt rfl _ _
  obtain ⟨y, my, r⟩ := H.noRoadblock c b mg md (.inl e) nv
  refine ⟨c, H, z, b, ⟨g, mg, d, md, .inl e, nv⟩, fun m => off z m rfl, y, my, off y my, ?_⟩
  cases dep
  · exact r.resolve_right fun a => a.1 one
  · exact r.resolve_left fun ⟨_, a, _⟩ => by rw [show (F1.mv z).ins = [] from one] at a; cases a
/-- the slot for virtual actions is empty at height 0 and holds the write-once key from height 1 -/
def PX : Nat → Par | 0 => P1 | _ + 1 => { P1 with vt := lock }
theorem okX : ∀ t, (upP P1 (PX t)).Ok | 0 => kitL.ok | _ + 1 => { kitL.ok with }
theorem runX {t vs s} (r : Run o1 (upP P1 (PX t)) (upH H1 H1) vs s) : Run o1 P1 H1 vs s := by
  induction r with
  | nil => exact .nil
  | snoc _ f e ih => exact .snoc ih f e
def SX (t : Nat) : Sound o1 (upP P1 (PX t)) (upH H1 H1) := let N := N1.toSound
  ⟨N.cut, N.nfC, N.chkC, N.fileC, N.exp, N.nf_tag, N.nf_inj, fun r nc f z => (N.once (runX r) nc f z).imp
    fun R mk b n sn ps rows a1 a2 a3 a4 a5 a6 a7 a8 => R mk b n sn ps rows a1 a2 a3 a4 a5 (runX a6) a7 (by cases t <;> exact a8)⟩
def FX : Fam o1 P1 H1 := ⟨PX, fun _ => H1, fun _ => box, fun | 0 => .plain (SX 0) rfl | t + 1 => lockSlot rfl (SX (t + 1)), fun | 0 => rfl | _ + 1 => rfl, okX⟩
def kX : Kit Nat := { kitL with P := PX 1, ok := okX 1, hl := nofun, slot := lockSlot rfl }
def c1 : List (TB Nat) := [((fmT.take 1).map ([·.1]), [])]
/-- a deposit at height 1 by seed sd, with coin sd, that carries the key -/
def locked (sd fee : Nat) : Option (Fm × List (Nat × Nat)) := do
  let pk (j : Nat) := (key kX sd j).pk o1 P1
  let (p, s) ← Scn.plan kX (Scn.idle {} 1) sd (pay kX [] [(pk 1, 5)] (-6) 1 (pk 0) sd) (vs := [(8, ⟨[9, 10], [0], [], []⟩)])
  let an ← (← runT c1).1.getLast?
  let ws ← p.wits o1 kX.P (nks kX sd) an (fun _ => none) (H1.build o1 (viewsT o1 P1 2 c1)) []
  pure (((p.body o1 kX.P H1 0 fee ws, an.n, an.word o1 P1), ws.map fun (v, s) => ⟨[], v, v.pos.map (·, np0), s⟩), s.log)
def blkX (sd fee : Nat) : TB Nat := ((locked sd fee).toList.map ([·.1.1]), [])
def chX (sd fee : Nat) : List (TB Nat) := [blkX sd fee] ++ c1
def wtX : WT Nat := fun t y k => ((([(3, 0), (4, 0), (3, 1)].filterMap fun (sd, fee) => (locked sd fee).map (·.1)).lookup y).getD []).getD k (wtT t y k)
def lgX := lgT ++ [3, 4].flatMap fun sd => ((locked sd 0).map (·.2)).getD []
def DX := callsOf FX wtX (chX 3 0) ++ (callsOf FX wtX (chX 4 0) ++ callsOf FX wtX (chX 3 1))
def tX : BT Nat := eval% BT.of kitL DX
abbrev bsX := bsOf o1 (chX 3 0)
abbrev vsX := viewsT o1 P1 2 (chX 3 0)
abbrev ZX := mkT o1 P1 2 wtX (chX 3 0)
theorem cxX : Cx o1 P1 DX := ⟨BT.nc (k := kitL) (t := tX) (by decide +kernel), kitL.num, kitL.ok⟩
theorem nlX : ∀ t h e r, ((FX.at' t).vt.leaf (val o1) h e r).1 = false | 0, _, _, _ => rfl | _ + 1, _, _, _ => rfl
theorem okTX : OkT FX (· ∈ lgX) DX false 2 bsX vsX ZX (mkM o1 P1 (chX 3 0)) := okOf cxX (subset_append_left _ _) nlX (by decide +kernel)
/-- With the slot on, all hypotheses hold for a bundle z that has a virtual action and shares another word with the chain. The conclusion gives a mined y with the same coin. -/
theorem noRoadblockT_slot : Cx o1 P1 DX ∧ OkT FX (· ∈ lgX) DX false 2 bsX vsX ZX (mkM o1 P1 (chX 3 0)) ∧
    ∃ z, (BOkT (FX.Au z.t) (FX.N z.t) (· ∈ lgX) DX 2 z ∧ AnchT o1 P1 H1 DX false 2 bsX vsX z) ∧ (∃ w, FX.virt z w) ∧
      (∃ g ∈ z.b.pairs, ∃ d ∈ shown (acts vsX), (d.2 = g.1 ∨ d.2 = g.2) ∧ ∀ R G, ¬ FX.virt (sh R G z) d.2) ∧
      ∃ y ∈ ZX, y.b ≠ z.b ∧ z.b.coin ≠ 0 ∧ y.b.coin = z.b.coin := by
  have H' := okOf (lg := lgX) cxX ((subset_append_right _ _).trans (subset_append_right _ _)) nlX (by decide +kernel)
  obtain ⟨z, mz, t, off, one, ⟨a, ma, va⟩, g, mg, d, md, e, nv⟩ : ∃ z ∈ mkT o1 P1 2 wtX (chX 3 1), z.t = c1.length ∧ (∀ y ∈ ZX, y.b ≠ z.b) ∧ (FX.mv z).ins = [] ∧
    (∃ a ∈ FX.aps z, a.isV o1 (FX.at' z.t) = true) ∧ ∃ g ∈ z.b.pairs, ∃ d ∈ shown (acts vsX), d.2 = g.1 ∧
      ¬ ∃ a ∈ FX.aps z, a.isV o1 (FX.at' z.t) = true ∧ (d.2 = a.g.1 ∨ d.2 = a.g.2) := by decide +kernel
  have b := (H'.body z mz).imp_right (AnchT.fork (p := [blkX 3 0]) t)
  have nv : ∀ R G, ¬ FX.virt (sh R G z) d.2 := fun _ _ v => nv (virt_sh.1 v)
  obtain ⟨y, my, r⟩ := okTX.noRoadblock cxX b mg md (.inl e) nv
  exact ⟨cxX, okTX, z, b, ⟨_, a, ma, va, .inl rfl⟩, ⟨g, mg, d, md, .inl e, nv⟩, y, my, off y my, r.resolve_left fun ⟨_, a, _⟩ => by rw [one] at a; cases a⟩
/-- All hypotheses but the last hold for a bundle z, the shown word is a word of its virtual action, and no mined bundle shares an input or a coin with z. -/
theorem virtualT_blocked : Cx o1 P1 DX ∧ OkT FX (· ∈ lgX) DX false 2 bsX vsX ZX (mkM o1 P1 (chX 3 0)) ∧
    ∃ z, (BOkT (FX.Au z.t) (FX.N z.t) (· ∈ lgX) DX 2 z ∧ AnchT o1 P1 H1 DX false 2 bsX vsX z) ∧
      (∃ g ∈ z.b.pairs, ∃ d ∈ shown (acts vsX), (d.2 = g.1 ∨ d.2 = g.2) ∧ FX.virt z d.2) ∧
      ¬ ∃ y ∈ ZX, (∃ n ∈ (FX.mv z).ins, n ∈ (FX.mv y).ins) ∨ (z.b.coin ≠ 0 ∧ y.b.coin = z.b.coin) := by
  have H' := okOf (lg := lgX) cxX ((subset_append_left _ _).trans (subset_append_right _ _)) nlX (by decide +kernel)
  obtain ⟨z, mz, t, r⟩ : ∃ z ∈ mkT o1 P1 2 wtX (chX 4 0), z.t = c1.length ∧
    (∃ g ∈ z.b.pairs, ∃ d ∈ shown (acts vsX), (d.2 = g.1 ∨ d.2 = g.2) ∧ ∃ a ∈ FX.aps z, a.isV o1 (FX.at' z.t) = true ∧ (d.2 = a.g.1 ∨ d.2 = a.g.2)) ∧
    ¬ ∃ y ∈ ZX, (∃ n ∈ (FX.mv z).ins, n ∈ (FX.mv y).ins) ∨ (z.b.coin ≠ 0 ∧ y.b.coin = z.b.coin) := by decide +kernel
  exact ⟨cxX, okTX, z, (H'.body z mz).imp_right (AnchT.fork t), r⟩
/-- the node refuses that bundle on top of the chain, and takes it after an empty block in place of the rival -/
theorem virtualT_refused : (runF FX (blkX 4 0 :: chX 3 0)).isSome = false ∧ (runF FX (blkX 4 0 :: ([], []) :: c1)).isSome = true := by decide +kernel
end Demo
end LedgerRules.Safe
#print axioms LedgerRules.Safe.Demo.noRoadblockT_instance
#print axioms LedgerRules.Safe.Demo.noRoadblockT_slot
#print axioms LedgerRules.Safe.Demo.virtualT_blocked
#print axioms LedgerRules.Safe.Demo.virtualT_refused
