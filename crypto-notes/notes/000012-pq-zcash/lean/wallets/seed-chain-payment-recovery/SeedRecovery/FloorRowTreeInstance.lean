import SeedRecovery.FloorRowTree
import TxidTree.TypedPathLinkExamples
import SignedFloor.FloorKernelInstance
/-! Kernel instance of endT (the txid tree with floor rows): a deposit, a payment y floored at 1, a payment z floored at 2 and mined at 4; the press on z opens X, and
    y's output and nullifier climb to X. Controls: a fork below the floor has no rows; words of two bodies do not climb. -/
set_option maxRecDepth 100000
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TxidNoteTree LedgerRules.Safe.SeedWalletLaws List Fam
abbrev FC : Fam o1 P1 H1 := Fam.const box N1 kitL.ok
theorem toF {ch as s} (h : ChainT o1 P1 H1 2 1 ch as s) : ChainF FC 2 (fun _ => 1) ch as s := by
  induction h with
  | nil => exact .nil
  | cons _ a ih => exact .cons ih a
/-- drop: y is left out, z is proved again on the fork -/
def stI (drop : Bool) : Option (List (TB Nat) × List Fm × List (Nat × Nat) × Plan Nat × Nat) := do
  let k := kitL; let pk (sd j : Nat) := (key k sd j).pk o1 P1; let rt (ch : List (TB Nat)) := rtT o1 P1 2 (bsOf o1 ch) ch.length
  let (p, s) ← Scn.planF {} 1 0 (pay k [] [(pk 1 1, 60), (pk 1 2, 30)] (-90) 0 (pk 1 0) 2)
  let a ← proveT [] 1 p 0; let c1 : List (TB Nat) := [([[a.1]], [])]
  let (y, s) ← s.planF 1 (rt c1) (pay k [(1, ← p.dr.outs[0]?)] [(pk 2 1, 60)] 0 0 (pk 1 0) 0)
  let b ← proveT c1 1 y 0; let c2 := ([[b.1]], []) :: c1
  let (z, s) ← s.planF 1 (rt c2) (pay k [(2, ← p.dr.outs[1]?)] [(pk 2 1, 30)] 0 0 (pk 1 0) 0)
  let c4 := .replicate 2 ([], []) ++ if drop then ([], []) :: c1 else c2
  let c ← proveT c4 1 z 0
  pure (([[c.1]], []) :: c4, [a, b, c], s.log, z, rt c2)
def chI (d : Bool) := ((stI d).map (·.1)).getD []
def wtI (d : Bool) : WT Nat := fun t y k => (((((stI d).map (·.2.1)).getD []).lookup y).getD []).getD k (wtT t y k)
def lgI := ((stI false).map (·.2.2.1)).getD []
def qI : SReq Nat := ((stI false).map (·.2.2.2.1.q)).getD ⟨⟨0, [], 0, 0, 0, 0, 0, []⟩, 0, [], [], none⟩
def eI : List (Nat × Nat) := ((stI false).map fun s => s.2.2.2.1.q.cells.map fun _ => (5, s.2.2.2.1.dr.gr)).getD []
def XI := ((stI false).map (·.2.2.2.2)).getD 0
def asI := ((runT (chI false)).map (·.1)).getD []
def cellsI (d : Bool) := (chI d).flatMap fun l => l.1.flatten.flatMap fun y => (range y.1.As.length).map (y, ·)
def rowsI (ch : List (TB Nat)) : List (FRow Nat Bool) := let bs := (bsOf o1 ch).map (blkR o1 P1 2)
  ⟨5, 0, false, replicate 5 (false, 0)⟩ :: (range (bs.length + 1)).flatMap fun n => (range (n + 1)).map fun i => ⟨5, (bs.take n).getD i 0, true, AppendTrees.path (nd o1 DomainTagNumber.nd) 0 5 (bs.take n) i⟩
def rowI (d : Bool) (y : Body Nat × Nat × Nat) (k : Nat) : Option (FRow Nat Bool) := (rowsI (chI false) ++ rowsI (chI true)).find? fun r =>
  r.p.length == 5 && P1.ok (flr (val o1) (y.1.vpub o1 P1 y.2.2 k) ((wtI d 0 y k).v o1 P1 2) r)
def fs (t : Nat) : List Nat := ((blocks (chI false)).getD t []).flatMap fsts
def gI (a b : Nat) : ClT Nat := let tb := paths ((bsOf o1 (chI false)).take 2); let n := (tb.lookup a).getD np0; let m := (tb.lookup b).getD np0
  ⟨(n.q, n.p1), (m.q, m.p1), n.ef, n.chg, n.sd, n.m, n.t1, n.p2, n.p3⟩
def w0 := (fs 1).getD 0 0
def w1 := (fs 1).getD 1 0
def BI := devC N1.sc (box.au o1 1) qI ++ opnFC o1 eI qI XI ++ clTC o1 (gI w0 w1)
def DI := (clearF FC 2 (chI false) asI ++ BI) ++ (cellsI false).flatMap fun (y, k) =>
  cellCT 2 N1.sc (lvOf o1 (bsOf o1 (chI false))) y k (wtI false 0 y k) ++ (rowI false y k).toList.flatMap (flrC o1)
def tI' : BT Nat := eval% BT.of kitL DI
theorem good_I : Cx o1 P1 DI ∧ (∃ ins, Facts o1 P1 H1 DI (· ∈ lgI) N1.nfC (blocks (chI false)) ins ∧ Base o1 (bsT o1 P1 2) DI (bcT o1) (blocks (chI false)) (rtT o1 P1 2 (bsOf o1 (chI false)))) ∧
    ∃ b, At (blocks (chI false)) 4 0 b ∧ DRun o1 DI (box.au o1 1) qI ∧ qI.hd = b.toHd ∧ qI.lo = 0 ∧ qI.cells.length = b.As.length ∧
      (bsT o1 P1 2).opn eI qI XI = true ∧ (bcT o1).opn eI qI XI ⊆ DI ∧ XI = rtT o1 P1 2 (bsOf o1 (chI false)) 2 ∧
      (bsT o1 P1 2).shows (gI w0 w1) XI w0 w1 = some 1 ∧ w0 ≠ w1 ∧ (bcT o1).shows (gI w0 w1) ⊆ DI := by
  have c : Cx o1 P1 DI := ⟨BT.nc (k := kitL) (t := tI') (by decide +kernel), kitL.num, kitL.ok⟩
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (by decide +kernel : (runT (chI false)).isSome = true)
  have h := toF (runT_ok e); rw [show a.1 = asI by rw [asI, e]; rfl] at h
  have k : ((cellsI false).all fun (y, k) => let x := wtI false 0 y k
    cellOk o1 P1 H1 box 2 1 1 y k x && lgI.contains (x.s.au, x.s.msg (val o1) P1 (y.1.spub o1 P1 k)) && (rowI false y k).isSome) = true := by decide +kernel
  have d : BI ⊆ DI := (subset_append_right _ _).trans (subset_append_left _ _)
  simp only [BI, append_subset (l := DI)] at d
  obtain ⟨out, sg⟩ := Option.isSome_iff_exists.1 (by decide +kernel : (sign o1 P1 box (fun _ _ => true) 1 qI).isSome = true)
  refine ⟨c, endT (g := 0) (j1 := fun _ => 1) (wt := wtI false) c h ((subset_append_left _ _).trans (subset_append_left _ _)) (fun l r e y my j lt => ?_)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) fun _ _ _ _ => rfl, ?_⟩
  · have m : (y, j) ∈ cellsI false := mem_flatMap.2 ⟨l, e.subset (.head _), mem_flatMap.2 ⟨y, my, mem_map_of_mem (mem_range.2 lt)⟩⟩
    have := all_eq_true.1 k _ m; simp only [Bool.and_eq_true, contains_iff_mem, Option.isSome_iff_exists] at this
    obtain ⟨⟨u, v⟩, r, er⟩ := this
    have f := find?_some er; simp only [Bool.and_eq_true, beq_iff_eq] at f
    exact ⟨⟨u, fun x q => mem_append_right _ (mem_flatMap.2 ⟨_, m, mem_append_left _ q⟩), v⟩, r, f.1, f.2,
      fun x q => mem_append_right _ (mem_flatMap.2 ⟨_, m, mem_append_right _ (by simpa only [er, Option.toList_some, flatMap_singleton] using q)⟩)⟩
  · obtain ⟨l, a1, b, a2, a3, a4, a5, a6, a7, a8, a9⟩ : ∃ l ∈ (blocks (chI false))[4]?, ∃ b ∈ l[0]?, qI.hd = b.toHd ∧ qI.lo = 0 ∧ qI.cells.length = b.As.length ∧
      LedgerRules.ChainCircuits.SeedWallet.opnF o1 eI qI XI = true ∧ XI = rtT o1 P1 2 (bsOf o1 (chI false)) 2 ∧ showsT o1 P1 2 (gI w0 w1) XI w0 w1 = some 1 ∧ w0 ≠ w1 := by decide +kernel
    exact ⟨b, ⟨l, a1, a2⟩, ⟨P1, H1, N1, box, _, 1, out, kitL.ok, sg, d.1.1, rfl⟩, a3, a4, a5, a6, d.1.2, a7, a8, a9, d.2⟩
/-- without y the chain and V on the txid tree accept z, but no true path of either chain gives z floor rows; a word of block 0 beside a word of y does not climb -/
theorem ctl_I : (runT (chI true)).isSome = true ∧ ((cellsI true).map fun (y, k) => (cellOk o1 P1 H1 box 2 1 1 y k (wtI true 0 y k), (rowI true y k).isSome)) = [(true, false), (true, true)] ∧
    showsT o1 P1 2 (gI w0 ((fs 0).getD 0 0)) XI w0 ((fs 0).getD 0 0) = none := by decide +kernel
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.good_I
#print axioms LedgerRules.Safe.Demo.ctl_I
