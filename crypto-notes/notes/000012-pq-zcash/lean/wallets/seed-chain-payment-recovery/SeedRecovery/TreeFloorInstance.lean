import SeedRecovery.VersionKit
import SeedRecovery.FloorRowTreeInstance
/-! Kernel instance on the ledger with the txid tree, under floor rows: the wallet presses a deposit, a fat and a thin payment; endT and funds. -/
namespace LedgerRules.Safe.SeedKitScenes
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.ChainCircuits.TxidNoteTree LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List Fam Lean
open LedgerRules.Safe.Ex (au vr Eβ Sl outN)
set_option maxRecDepth 100000
deriving instance ToExpr for ClT
deriving instance ToExpr for NP
deriving instance ToExpr for CW
abbrev PT := SReq Nat × Evd Nat Eβ (ClT Nat)
structure ST where
  ch : List (TB Nat) := []
  fm : List Fm := []
  prs : List PT := []
  fl : List (FRow Nat Bool) := []
  deriving ToExpr
def ST.go (s : ST) (a : Ak (ClT Nat)) : Option (Plan Nat × ST) := do
  let (p, ev) ← plan a (rtT o1 P1 2 (bsOf o1 s.ch) a.h) 1; let f ← proveT s.ch a.sd p 1; let bs := (bsOf o1 s.ch).map (blkR o1 P1 2)
  pure (p, ⟨([[f.1]], []) :: s.ch, f :: s.fm, (p.q, ev) :: s.prs, ⟨a.salt, bs.getD (a.h - 1) 0, true, pathOf o1 DomainTagNumber.nd 5 bs (a.h - 1)⟩ :: s.fl⟩)
/-- 1: deposit; 2: fat; 5: thin, floored at 3 -/
def storyI : Option ST := do
  let a := shV 0 1 11 1 3
  let (p, s) ← ST.go { ch := [([], [])] } a
  let i := chgV a p; let a := payV 0 1 12 2 5 i (fatV 0 2 1 1) 10
  let (p, s) ← s.go a
  let tb := paths (bsOf o1 s.ch); let n ← tb.lookup ((outN p).cm o1)
  let g : ClT Nat := ⟨(n.q, n.p1), (n.q, n.p1), n.ef, n.chg, n.sd, n.m, n.t1, n.p2, n.p3⟩
  pure (← ST.go { s with ch := ([], []) :: ([], []) :: s.ch } (payV 0 1 13 3 8 (chgV a p) (thinV 0 (outN p) i g) 7)).2
@[irreducible] def sI : ST := eval% storyI.getD {}
def wI : WT Nat := fun _ y k => ((sI.fm.lookup y).getD []).getD k ⟨[], vwOf o1 (fun _ => none) (y.1.vpub o1 P1 0 0), [], swOf o1 (fun _ => none) (y.1.spub o1 P1 0)⟩
def lI := sI.prs.map fun p => (p.1.tau.getD (au 1), p.1.msg o1 P1)
def aI := ((runT sI.ch).map (·.1)).getD []
def cI := sI.ch.flatMap fun l => l.1.flatten.flatMap fun y => (range y.1.As.length).map (y, ·)
def lsI (p : PT) := (XV 0).check o1 P1 Demo.H1 (bsT o1 P1 2) (au 1) (vr 1) p.1 p.2
def dI := clearF FC 2 sI.ch aI ++ (cI.flatMap (fun y => cellCT 2 N1.sc (lvOf o1 (bsOf o1 sI.ch)) y.1 y.2 (wI 0 y.1 y.2)) ++ (sI.fl.flatMap (flrC o1) ++
  (sI.prs.flatMap (fun p => devC N1.sc (au 1) p.1 ++ chkC o1 P1 (XV 0) (bcT o1) N1.nfC (au 1) (vr 1) p.1 p.2) ++ shwC o1 P1 (XV 0) (au 2) (vr 2) 1)))
def mI := mined (blocks sI.ch) sI.prs (·.1)
theorem tree_run : mI.map (fun y => (y.2.1, ((lsI y.1).getD []).map fun a => (a.fat, a.nt.v.toNat))) = [(1, []), (2, [(true, 10)]), (5, [(false, 7)])] ∧
    Safe.SeedWalletLaws.H1 o1 P1 Demo.H1 (XV 0) (bsT o1 P1 2) dI (bcT o1) N1.nfC (· ∈ lI) (au 1) (vr 1) ∧ (∃ ins, Funds o1 P1 Demo.H1 (XV 0) (bsT o1 P1 2) dI (bcT o1) N1.nfC (· ∈ lI) (blocks sI.ch) ins) ∧
    ∀ y ∈ mI, Mn o1 P1 Demo.H1 (XV 0) (bsT o1 P1 2) dI (bcT o1) N1.nfC (blocks sI.ch) (au 1) (vr 1) y.1.1 y.1.2 ((lsI y.1).getD []) y.2.1 y.2.2.1 y.2.2.2 ∧
      ∀ a ∈ (lsI y.1).getD [], .cr (lcr o1 (XV 0) a 1 y.2.1) ∈ (XV 0).Rec o1 P1 Demo.H1 (au 2) (vr 2) ((blocks sI.ch).take (y.2.1 + 1)) := by
  have c : Cx o1 P1 dI := ⟨BT.nc (k := kitL) (t := eval% BT.of kitL dI) (by decide +kernel), kitL.num, kitL.ok⟩
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (by decide +kernel : (runT sI.ch).isSome = true)
  have h := toF (runT_ok e); rw [show a.1 = aI by rw [aI, e]; rfl] at h
  obtain ⟨k1, k⟩ := append_subset.1 (Subset.refl dI); obtain ⟨k2, k⟩ := append_subset.1 k; obtain ⟨k3, k⟩ := append_subset.1 k; obtain ⟨k4, k5⟩ := append_subset.1 k
  have w : ∀ y ∈ cI, let x := wI 0 y.1 y.2; cellOk o1 P1 Demo.H1 box 2 1 1 y.1 y.2 x = true ∧ (x.s.au, x.s.msg (val o1) P1 (y.1.1.spub o1 P1 y.2)) ∈ lI ∧
    ∃ r ∈ sI.fl, r.p.length = 5 ∧ P1.ok (flr (val o1) (y.1.1.vpub o1 P1 y.1.2.2 y.2) (x.v o1 P1 2) r) = true := by decide +kernel
  obtain ⟨ins, F, A⟩ := endT (Sg := (· ∈ lI)) (g := 0) (j1 := fun _ => 1) (wt := wI) c h k1 (fun l r e y my j lt => by
    have m : (y, j) ∈ cI := mem_flatMap.2 ⟨l, e.subset (.head _), mem_flatMap.2 ⟨y, my, mem_map_of_mem (mem_range.2 lt)⟩⟩
    obtain ⟨u, v, r, mr, f1, f2⟩ := w _ m; have a := fsub k2 m; have b := fsub k3 mr
    exact ⟨⟨u, fun _ q => a q, v⟩, r, f1, f2, b⟩) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) fun _ _ _ _ => rfl
  have ok : ∀ p ∈ sI.prs, (sign o1 P1 box (fun _ _ => true) 1 p.1).isSome = true ∧ lsI p = some ((lsI p).getD []) ∧ (p.1.tau.getD (au 1) = au 1 → p.1.tau = none) ∧
    ∀ a ∈ (lsI p).getD [], (XV 0).shw o1 P1 (au 2) (vr 2) 1 = some (lfp o1 (XV 0) a) := by decide +kernel
  have pr : ∀ p ∈ sI.prs, Press o1 P1 Demo.H1 (XV 0) (bsT o1 P1 2) dI (bcT o1) N1.nfC (au 1) (vr 1) p.1 p.2 ((lsI p).getD []) := fun p m =>
    let ⟨_, sg⟩ := Option.isSome_iff_exists.1 (ok p m).1; let ⟨u, v⟩ := append_subset.1 (fsub k4 m); ⟨⟨P1, Demo.H1, N1, box, _, 1, _, kitL.ok, sg, u, rfl⟩, (ok p m).2.1, v⟩
  have G : Safe.SeedWalletLaws.H1 o1 P1 Demo.H1 (XV 0) (bsT o1 P1 2) dI (bcT o1) N1.nfC (· ∈ lI) (au 1) (vr 1) := fun m l =>
    let ⟨p, mp, e⟩ := mem_map.1 l; ⟨_, _, _, pr p mp, (ok p mp).2.2.1 (congrArg Prod.fst e), congrArg Prod.snd e⟩
  have f := funds c (lawV rfl 0) F A
  refine ⟨by decide +kernel, G, ⟨ins, f⟩, fun y m => ?_⟩
  obtain ⟨m1, m2, m3⟩ := mined_ok m
  exact ⟨⟨pr _ m1, m2, congrArg _ m3⟩, fun a ma => (f.line ⟨pr _ m1, m2, congrArg _ m3⟩ ma (.inr G) ((ok _ m1).2.2.2 a ma) k5).resolve_right fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, x⟩ => noFail (by decide) x⟩
end LedgerRules.Safe.SeedKitScenes
#print axioms LedgerRules.Safe.SeedKitScenes.tree_run
