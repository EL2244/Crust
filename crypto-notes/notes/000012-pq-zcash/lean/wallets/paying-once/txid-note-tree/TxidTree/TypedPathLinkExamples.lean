import TxidTree.TypedPathLink
import LedgerRules.SafeNonVacuity
/-! Non-vacuity of linkT, recordT and linkF, kernel-checked on a hash with collisions (files by hQuad, lag 1): two stamps and a mint in block 0, idle blocks,
    then one bundle of two cells spends an output, a fee change and the mint two epochs on, lifted by a stranger. Controls: respend, foreign path, cap. -/
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TxidNoteTree List Fam
abbrev o1 := kitL.o
abbrev P1 := kitL.P
abbrev H1 := hQuad P1 false false 1 2 4
def N1 : Slot o1 P1 H1 := .plain (hQuad_sound (two := false) (cv := false) o1 kitL.ok nofun 1 2 4 kitL.ord kitL.num (split_plain o1 P1)) rfl
def runT : List (TB Nat) → Option (List (Anc Nat) × ChainCircuits.St Nat (H1.S Nat))
  | [] => some ((Arch.init o1 P1 H1).ancs, genesis o1 P1 H1)
  | l :: r => (runT r).bind fun a => (applyT o1 P1 H1 2 1 a.2 l).toOption.map fun s => (a.1 ++ [newAnc o1 P1 H1 a.2 (viewT o1 P1 2 l) s.hs], s)
theorem runT_ok : ∀ {ch a}, runT ch = some a → ChainT o1 P1 H1 2 1 ch a.1 a.2
  | [], _, e => by cases e; exact .nil
  | l :: r, _, e => by
    obtain ⟨b, q, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨s, p, rfl⟩ := Option.map_eq_some_iff.1 e
    refine .cons (runT_ok q) ?_
    cases u : applyT o1 P1 H1 2 1 b.2 l <;> rw [u] at p <;> cases p; rfl
def dp1 (l : List Nat) := (2 * l.length - 1).log2
def np0 : NP Nat := ⟨0, [], 0, 0, 0, 0, 0, 0, [], [], .replicate (2 + P1.dH) (false, 0)⟩
def paths (c : List (List (TxidNoteTree.Mem Nat))) : List (Nat × NP Nat) := c.zipIdx.flatMap fun (b, h) => b.zipIdx.flatMap fun (y, j) =>
  let up (u : Nat) : NP Nat := { np0 with
    p2 := pathOf o1 DomainTagNumber.wb (dp1 (y.ids o1 P1)) (y.ids o1 P1) u, p3 := pathOf o1 DomainTagNumber.nd 2 (b.map (Mem.word o1 P1)) j ++ pathOf o1 DomainTagNumber.nd P1.dH (c.map (blkR o1 P1 2)) h }
  if j = 0 then (y.ids o1 P1).zipIdx.map fun (x, u) => (x, { up u with kind := 2 }) else y.bodies.zipIdx.flatMap fun (x, u) =>
    let q := quads o1 (x.pairs.map (·.1)); let w := wIn o1 P1 x; let hq := q.map (o1.H DomainTagNumber.wc)
    let mk (kind i : Nat) : NP Nat := { up u with
      kind, q := q.getD (i / 4) [], ef := w.getD 0 0, chg := w.getD 1 0, m := w.getD 3 0, t0 := w.getD 4 0, t1 := w.getD 5 0, p1 := pathOf o1 DomainTagNumber.wt (dp1 hq) hq (i / 4) }
    (x.cmF, mk 1 0) :: x.pairs.zipIdx.map fun (g, i) => (g.1, mk 0 i)
abbrev Fm := (Body Nat × Nat × Nat) × List (CW Nat)
def proveT (ch : List (TB Nat)) (sd : Nat) (p : Plan Nat) (fee : Nat) : Option Fm := do
  let an ← (← runT ch).1.getLast?; let tb := paths (bsOf o1 ch)
  let ws ← p.wits o1 P1 (nks kitL sd) an (fun x => (tb.lookup x).map fun n => .replicate P1.dI (false, 0) ++ n.p3.drop 2) (H1.build o1 (viewsT o1 P1 2 ch)) []
  pure ((p.body o1 P1 H1 (P1.x an.n) fee ws, an.n, an.word o1 P1),
    ws.map fun (v, s) => ⟨[], v, v.pos.map fun y => (y, if y.sp then (tb.lookup (y.cm (val o1) P1 v.rho)).getD np0 else np0), s⟩)
def liftT (ch : List (TB Nat)) (f : Fm) : Option Fm := do
  let a ← runT ch; let an ← a.1.getLast?; let l ← Arch.lift o1 P1 ⟨a.2, [], [], a.1⟩ f.1.2.1 an.n
  pure ((f.1.1, an.n, an.word o1 P1), f.2.map fun c => { c with ls := l :: c.ls })
def storyT : Option (List (TB Nat) × List Fm × List (Nat × Nat) × Plan Nat) := do
  let k := kitL; let pk (sd j : Nat) := (key k sd j).pk o1 P1; let idle (n : Nat) : List (TB Nat) := .replicate n ([], [])
  let (p, s) ← Scn.plan k {} 1 (pay k [] [(pk 1 1, 60), (pk 1 2, 30)] (-100) 10 (pk 1 0) 2)
  let (q, s) ← s.plan k 2 (pay k [] [(pk 2 1, 5)] (-5) 0 (pk 2 0) 4)
  let a ← proveT [] 1 p 3; let b ← proveT [] 2 q 0
  let m : Note Nat := ⟨pk 1 2, mintPsi o1 9, 6, 40⟩
  let ch := idle 9 ++ [([[a.1], [b.1]], [(9, kOf (val o1) m.rcm m.pk, 40)])]
  let n ← p.dr.outs[0]?
  let (r, s) ← (s.idle 10).plan k 1 (pay k [(1, n), (0, atFee (← p.q.chg o1 P1) 3), (2, m)] [(pk 2 2, 105)] 0 2 (pk 1 0) 0) [0, 1, 2, 3]
  let (t, s) ← s.plan k 1 (pay k [(1, n)] [] 60 0 (pk 1 0) 0)
  let c ← liftT (idle 2 ++ ch) (← proveT ch 1 r 1)
  pure (([[c.1]], []) :: idle 2 ++ ch, [a, b, c], s.log, t)
def ch0 := (storyT.map (·.1)).getD []
def chT : List (TB Nat) := .replicate 5 ([], []) ++ ch0
def fmT := (storyT.map (·.2.1)).getD []
def lgT := (storyT.map (·.2.2.1)).getD []
def asT := ((runT chT).map (·.1)).getD []
def wtT : WT Nat := fun _ y k => ((fmT.lookup y).getD []).getD k ⟨[], vwOf o1 (fun _ => none) (y.1.vpub o1 P1 0 0), [], swOf o1 (fun _ => none) (y.1.spub o1 P1 0)⟩
def cells := chT.flatMap fun l => l.1.flatten.flatMap fun y => (range y.1.As.length).map (y, ·)
/-- the builder's side, epoch 3 (a late form: its second words are filed) -/
def ep3 := ((bsOf o1 chT).drop (3 * 2^P1.lgE)).take (2^P1.lgE)
def F3 := filedB 3 ep3
def tq (i : Nat) := bld o1 (sortW o1 F3) 0 i
def rd3 (g : Nat) := (([0, 1, 2, 3].map tq).findSome? (·.find o1 g)).getD ([], [])
def DR := nodeCalls o1 P1 2 P1.lgE ep3 ++ ((tq 0).calls o1 ++ (tq 1).calls o1 ++ (tq 2).calls o1 ++ (tq 3).calls o1) ++ F3.flatMap fun g => rdCalls (rd3 g)
def DL := (clearT 2 N1.sc chT asT ++ DR) ++ cells.flatMap fun (y, k) => cellCT 2 N1.sc (lvOf o1 (bsOf o1 chT)) y k (wtT 0 y k)
def tL : BT Nat := eval% BT.of kitL DL
abbrev ZL := mkT o1 P1 2 wtT chT
theorem good_L : ∃ c : Cx o1 P1 DL, OkT (Fam.const box N1 c.ok) (· ∈ lgT) DL false 2 (bsOf o1 chT) (viewsT o1 P1 2 chT) ZL (mkM o1 P1 chT) ∧
    (mkM o1 P1 chT).length = 1 ∧ ZL.map (fun z => (z.t, z.b.x, (z.sps o1 P1).length)) = [(0, 0, 0), (0, 0, 0), (12, 2, 3)] ∧
    fmT.map (·.2.map fun c => (c.ls.length, (c.pn.filter (·.1.sp)).map (·.2.kind))) = [[(0, [])], [(0, [])], [(1, [0, 1]), (1, [2])]] := by
  have c : Cx o1 P1 DL := ⟨BT.nc (k := kitL) (t := tL) (by decide +kernel), kitL.num, kitL.ok⟩
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (by decide +kernel : (runT chT).isSome = true)
  have h := runT_ok e; rw [show a.1 = asT by rw [asT, e]; rfl] at h
  have k : (cells.all fun (y, k) => let x := wtT 0 y k; cellOk o1 P1 H1 box 2 1 1 y k x && lgT.contains (x.s.au, x.s.msg (val o1) P1 (y.1.spub o1 P1 k))) = true := by decide +kernel
  refine ⟨c, linkT (k1 := 1) c h ((subset_append_left _ _).trans (subset_append_left _ _)) (fun l r e y my j lt => ?_) (by decide +kernel) (by decide +kernel) fun _ _ _ => rfl, by decide +kernel⟩
  have m : (y, j) ∈ cells := mem_flatMap.2 ⟨l, e.subset (.head _), mem_flatMap.2 ⟨y, my, mem_map_of_mem (mem_range.2 lt)⟩⟩
  have := all_eq_true.1 k _ m; simp only [Bool.and_eq_true, contains_iff_mem] at this
  exact ⟨this.1, fun x q => mem_append_right _ (mem_flatMap.2 ⟨_, m, q⟩), this.2⟩
theorem good_R : ∃ a, runT chT = some a ∧ F3.length = 4 ∧
    linkQuad (val o1) (chQuad o1 false (setOf P1 false (viewsT o1 P1 2 chT)) 3) 3 3 ([0, 1, 2, 3].map fun i => (tq i).word o1) = H1.root o1 a.2.hs := by
  obtain ⟨c, H, _⟩ := good_L
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (by decide +kernel : (runT chT).isSome = true)
  have h := runT_ok e
  have d : DR ⊆ DL := (subset_append_right _ _).trans (subset_append_left _ _)
  simp only [DR, append_subset (l := DL)] at d
  refine ⟨a, e, by decide +kernel, recordT kitL.ord c h H (f := 3) (by decide +kernel) (B := 2 ^ 64) (L := F3) (l := 0) (rd := rd3) (by decide) (by decide +kernel) d.1.1
    (covB_live (length_take_le ..) d.1.1 (fun b m => H.wf c h b (mem_of_mem_drop (mem_of_mem_take m))) fun b m y my => ?_) (by simp only [append_subset]; exact d.1.2)
    (fun g m y q => d.2 (mem_flatMap.2 ⟨g, m, q⟩)) (by decide +kernel)⟩
  obtain ⟨l, _, rfl⟩ := mem_map.1 (mem_of_mem_drop (mem_of_mem_take m))
  unfold mems at my; split at my; cases my
  obtain ⟨k, _, rfl⟩ := mem_map.1 my; exact ⟨_, rfl⟩
/-- a parameter change at height 5: file depth 0 > 1, rows 1 > 4, both climb depths 0 > 1; notes born before are spent after -/
def dU (t : Nat) : Nat := if t < 5 then 0 else 1
abbrev HU (t : Nat) := hQuad P1 false false (dU t) 2 (1 + 3 * dU t)
theorem runUUp {t vs s} (r : Run o1 (upP P1 P1) (upH H1 (HU t)) vs s) : Run o1 P1 (HU t) vs s := by
  induction r with
  | nil => exact .nil
  | snoc _ f e ih => exact .snoc ih f e
def FU : Fam o1 P1 H1 where
  p _ := P1
  h := HU
  Au _ := box
  N t := let N := hQuad_sound (two := false) (cv := false) o1 kitL.ok nofun (dU t) 2 (1 + 3 * dU t) kitL.ord kitL.num (split_plain o1 P1)
    .plain ⟨N.cut, N.nfC, N.chkC, N.fileC, N.exp, N.nf_tag, N.nf_inj, fun r nc f z => (N.once (runUUp r) nc f z).imp
      fun R mk b n sn ps rows a1 a2 a3 a4 a5 a6 => R mk b n sn ps rows a1 a2 a3 a4 a5 (runUUp a6)⟩ rfl
  nf _ := rfl
  ok _ := kitL.ok
def runU : List (TB Nat) → Option (List (Anc Nat) × ChainCircuits.St Nat (H1.S Nat))
  | [] => some ((Arch.init o1 P1 H1).ancs, genesis o1 P1 H1)
  | l :: r => (runU r).bind fun a => (applyT o1 (FU.at' r.length) (upH H1 (FU.h r.length)) 2 (dU r.length) a.2 l).toOption.map fun s => (a.1 ++ [newAnc o1 P1 H1 a.2 (viewT o1 P1 2 l) s.hs], s)
theorem runU_ok : ∀ {ch a}, runU ch = some a → ChainF FU 2 dU ch a.1 a.2
  | [], _, e => by cases e; exact .nil
  | l :: r, _, e => by
    obtain ⟨b, q, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨s, p, rfl⟩ := Option.map_eq_some_iff.1 e
    refine .cons (runU_ok q) ?_
    cases u : applyT o1 (FU.at' r.length) (upH H1 (FU.h r.length)) 2 (dU r.length) b.2 l <;> rw [u] at p <;> cases p; rfl
def wtU : WT Nat := fun t y k => let c := wtT t y k
  if t < 5 then { c with v0 := { c.v0 with hist := ((HU t).build o1 [] (c.v0.pos.map (·.key (val o1) P1 0))).getD [] } } else c
def cellsU : List (TB Nat) → List (Nat × (Body Nat × Nat × Nat) × Nat)
  | [] => [] | l :: r => cellsU r ++ l.1.flatten.flatMap fun y => (range y.1.As.length).map (r.length, y, ·)
def asU := ((runU ch0).map (·.1)).getD []
def DU := clearF FU 2 ch0 asU ++ (cellsU ch0).flatMap fun (t, y, k) => cellCT 2 (FU.N t).sc (lvOf o1 (bsOf o1 ch0)) y k (wtU t y k)
def tU : BT Nat := eval% BT.of kitL DU
theorem good_U : Cx o1 P1 DU ∧ OkT FU (· ∈ lgT) DU false 2 (bsOf o1 ch0) (viewsT o1 P1 2 ch0) (mkT o1 P1 2 wtU ch0) (mkM o1 P1 ch0) ∧
    (mkT o1 P1 2 wtU ch0).map (fun z => (z.t, (z.vw 0).hist.length, (z.sps o1 P1).length)) = [(0, 5, 0), (0, 5, 0), (12, 8, 3)] := by
  have c : Cx o1 P1 DU := ⟨BT.nc (k := kitL) (t := tU) (by decide +kernel), kitL.num, kitL.ok⟩
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (by decide +kernel : (runU ch0).isSome = true)
  have h := runU_ok e; rw [show a.1 = asU by rw [asU, e]; rfl] at h
  have k : ((cellsU ch0).all fun (t, y, k) => let x := wtU t y k
    cellOk o1 (FU.at' t) (upH H1 (FU.h t)) (FU.Au t) 2 (dU t) (dU t) y k x && lgT.contains (x.s.au, x.s.msg (val o1) (FU.at' t) (y.1.spub o1 (FU.at' t) k))) = true := by decide +kernel
  refine ⟨c, linkF (j1 := dU) c h (subset_append_left _ _) (fun l r e y my j lt => ?_) (by decide +kernel) (by decide +kernel) fun _ _ _ _ => rfl, by decide +kernel⟩
  have m : (r.length, y, j) ∈ cellsU ch0 := by
    obtain ⟨p, e⟩ := e; rw [← e]; clear e
    induction p with
    | nil => exact mem_append_right _ (mem_flatMap.2 ⟨y, my, mem_map_of_mem (mem_range.2 lt)⟩)
    | cons _ _ ih => exact mem_append_left _ ih
  have := all_eq_true.1 k _ m; simp only [Bool.and_eq_true, contains_iff_mem] at this
  exact ⟨this.1, fun x q => mem_append_right _ (mem_flatMap.2 ⟨_, m, q⟩), this.2⟩
/-- a second spend of the output, i blocks on: accepted by node and V? -/
def again (i : Nat) (ch : List (TB Nat)) : Bool := storyT.any fun s => let ch := .replicate i ([], []) ++ ch
  (proveT ch 1 s.2.2.2 0).any fun f => (runT (([[f.1]], []) :: ch)).isSome && f.2.zipIdx.all fun (c, k) => cellOk o1 P1 H1 box 2 1 1 f.1 k c
/-- refused after the spend, taken before it; a path of another note fails; four stamps break the cap -/
theorem controls : again 0 ch0 = false ∧ again 5 ch0 = false ∧ again 0 ch0.tail = true ∧ again 5 ch0.tail = true ∧
    (fmT.drop 2).all (fun f => f.2.zipIdx.any fun (c, k) => !cellOk o1 P1 H1 box 2 1 1 f.1 k { c with pn := (c.pn.map (·.1)).zip (c.pn.map (·.2)).reverse }) = true ∧
    (runT [([[], [], []], [])]).isSome = true ∧ (runT [([[], [], [], []], [])]).isSome = false := by decide +kernel
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.good_L
#print axioms LedgerRules.Safe.Demo.good_R
#print axioms LedgerRules.Safe.Demo.good_U
#print axioms LedgerRules.Safe.Demo.controls
