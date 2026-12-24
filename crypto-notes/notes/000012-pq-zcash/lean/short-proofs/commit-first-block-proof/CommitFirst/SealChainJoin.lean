import RecursiveGate.CompiledChainTest
import CommitFirst.HeadLocalPremises
/-! The protocol in the seal's slot, joined to the end rec_all. -/
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace CompiledCircuits.Cfg
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.DerivationTables
open RecursiveGate hiding Asg Rg
variable {σ τ ρ : Type} (b : Ln3 σ τ ρ) (l : List (Ln3 σ τ ρ)) (g : TowerProofs.Rows.D → Option Crt) (sh : TowerProofs.Rows.D → Rgy) (ex : TowerProofs.Rows.D → Ex) (m : PS W4) (cap cbLn : ℕ) (L : Lim) (S : TowerProofs.Rows.D → Shp) (z : TowerProofs.Rows.D → Fs) (ct : TowerProofs.Rows.D → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct) (sv : TowerProofs.Rows.D → AdQ) (ad : TowerProofs.Rows.D → ℕ → RecursiveVerifier.NodeText.S → GenericNodeText.AdC) (lane : ℕ) (img : TerminalVerifier.D4 → CommitFirst.ByteVerifier.Img) (ci : TowerProofs.Rows.D → TerminalVerifier.D4) (ht : TerminalVerifier.D4 → LayoutChecks.Hint)
/-- mixAll with topF for topB, and the block's length free: mixS, and on each row of the recursion the rest of recAll, the node's record, the order of the service child -/
def mixF : Bool := mixS b l g sh ex m cap cbLn L S z ct sv && (b :: l).all fun x => let p := x.2.1.pin; let k := decW ⟨p.a, p.b, p.c, p.d⟩; let _ := S p
  !isC ex x || (fitB && (gtH x.2.1.c (z p) (ct p) (ad p) k).ok && CommitFirst.topF (gtH x.2.1.c (z p) (ct p) (ad p) k) (rgy sh p) lane (img (ci p)) (ht (ci p)) && ((RootCheck.rootB k (z p).k (reg (z p).b) 65 11 7 && MaskedVerifierText.firstOk (HiddenChild.text (HiddenChild.SP x.2.1.c.chid)) 62) &&
    (IndexedVerifierText.firstOk (ServiceTables.text (ServiceTables.SP x.2.1.c.chid)) 29 && let f := fun r : Rgy => [r.n, r.rk, r.pool]; f (sh p) = f (RootCheck.rgy k (z p).k (reg (z p).b) 65 11))))
variable {b l g sh ex m cap cbLn L S z ct sv ad lane img ci ht}
attribute [local irreducible] Gt.ok CommitFirst.topF RootCheck.rootB fitB MaskedVerifierText.firstOk IndexedVerifierText.firstOk recWide okKS svOk in
/-- mixAll and topF give the test, at any block lengths -/
theorem mixF_of (n : TowerProofs.Rows.D → ℕ) (o : mixAll b l g sh ex m cap cbLn L S z ct sv ad = true) (f : ∀ x ∈ b :: l, let p := x.2.1.pin; isC ex x = true →
    CommitFirst.topF (gtH (S := S p) x.2.1.c (z p) (ct p) (ad p) (decW ⟨p.a, p.b, p.c, p.d⟩)) { rgy sh p with blk := n p } lane (img (ci p)) (ht (ci p)) = true) :
    mixF b l g (fun p => { sh p with blk := n p }) ex m cap cbLn L S z ct sv ad lane img ci ht = true := by
  obtain ⟨o, r⟩ := Bool.and_eq_true_iff.1 o
  refine Bool.and_eq_true_iff.2 ⟨o, all_eq_true.2 fun x j => ?_⟩
  have r := all_eq_true.1 r x j; have f := f x j
  cases i : isC ex x; rfl
  simp only [i, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, cons.injEq] at r f ⊢
  exact ⟨⟨r.1.1, f trivial⟩, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, trivial⟩
#print axioms mixF_of
set_option maxHeartbeats 800000 in
open Classical in
attribute [local irreducible] DevX NestKS GivesKS UnitsS tabX LostP LostC FrameRows.GoodFrame Files TwoLoose OrBreak ckK okKS kA LedgerRules.RecursiveRows.RecursiveSoundness.Tied recOk blkW DerivationTables.kept DerivationTables.Rows DerivationTables.Logs checkSv AllSK DecSK tabSv BrkD Dec cal Svc Ver sgs Links DerivationTables.pool AllK digest hdr FrameRows.trap rt cE KeyHit Gt.ok CommitFirst.LocN CommitFirst.ListsN CommitFirst.topF CommitFirst.VfF CommitFirst.chkG nodeR recWide RootCheck.topB fitB mixX MaskedVerifierText.firstOk IndexedVerifierText.firstOk RootCheck.rootB RootCheck.rgy in
/-- the chain's end: rec_chainP with the protocol's check under real BLAKE3, LocN for Loc, ListsN for Lists; hs = the slice calls -/
theorem fc_chainN [Fact (CommitFirst.ByteVerifier.cOk = true)] (o : mixF b l g sh ex m cap cbLn L S z ct sv ad lane img ci ht = true) : ∃ k : tabX b l ex = true, let h := tab_ex k; let cs := cfg b l; let W := rw b l; let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12; let A := tableOf b l ex m cap
    let kc := fun r => isC ex ((b :: l).getD r b); let cy := fun t => kc (idx l t); let gy := fun t => rgy sh (W (idx l t)).pin; let Z := fun t => z (W (idx l t)).pin; let N := fun t => S (W (idx l t)).pin; let Γ := fun t => gtH (S := N t) (cs t) (Z t) (ct (W (idx l t)).pin) (ad (W (idx l t)).pin) (decW (gy t).key)
    (∀ R, TiedBase (famX cy h R) A c.d 1) ∧ (∀ t, cy t = true → recWide (S := N t) (cs t) (Z t) (ct (W (idx l t)).pin) (decW (gy t).key) = true ∧ recAll (S := N t) (cs t) (Z t) (ct (W (idx l t)).pin) (ad (W (idx l t)).pin) (decW (gy t).key) = true ∧
      ∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllK c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧
    (∀ t, cy t = true → ∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllSK c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧ ∃ (n : ∀ r, (W r).c.ts = 1) (Dn : ℕ → _), (∀ r, kc r = false → TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB (W r).m = (W r).pin ∧ GivesKS ((b :: l).getD r b) (n r) (Dn r) (g (W r).pin)) ∧
    ∀ G, AllK c.chid G → AllSK c.chid G → ∃ (tb : ℕ → _) (ts : ℕ → Asg → _), ∀ ptr pa (st : LedgerRules.Bytes → LedgerRules.Bytes) (Ck : ℕ → Ask → Bool), (∀ t q, let r := W (idx l t); cy t = false → Ck t q = true → ckK ptr pa st r.cap r.m (g r.pin).isSome q = true) →
    ∀ ln v0 sub must, let q := laneC b l ln v0 sub must
    let id := fun t => ci (W (idx l t)).pin
    ∀ ls ch s Ak Q0, AccX I c.P (H0 cs) (schC cs) (brAt b l ex) (fun _ => L) (laneNet (primL ln v0) I.o q) Ck (fun t y => !cy t || sealOk I.o (cs t).P (gy t) (CommitFirst.VfF (Γ t).R (CommitFirst.chkG CommitFirst.realB (img (id t)) (id t))) st y.1 y.2) ls ch s Ak Q0 →
    ∀ Cs hs, Same Cs G → let Bl := WB realC Cs; (∀ y ∈ Q0.filter (cy ·.1), CommitFirst.LocN (Γ y.1) ((Γ y.1).Blocks Cs) Bl (img (id y.1)) (id y.1) (ht (id y.1)) hs (gy y.1) I.o (cs y.1).P y.2.1 (st y.2.2).tail) →
    ∃ X : ℕ × Pack W4 × LedgerRules.Bytes → List (ℕ × Asg), (∀ y ∈ Q0.filter (cy ·.1), CommitFirst.ListsN (Γ y.1) ((Γ y.1).Blocks Cs) Bl (img (id y.1)) (id y.1) (ht (id y.1)) hs (gy y.1) I.o (cs y.1).P y.2.1 (st y.2.2).tail (X y)) ∧
    let Q := Q0.filter (cy ·.1); let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs
    let ob := fun y => DerivationTables.pool (S := N y.1) (cs y.1) (Z y.1) I (X y); let sp := fun y => (ob y).flatMap (·.2.2); let sg := fun t a u => decide (∃ y ∈ Q, y.1 = t ∧ ∃ x ∈ X y, ∃ v ∈ sgs (cs t) (Z t).d x.1 x.2, (cs t).Ver v (a, u))
    let Ds := Q.flatMap fun y => ((X y).filter (·.1 = 3)).flatMap fun x => rt I.x.o ChildRows.KA0 (((cs y.1).tabSv (ts y.1 x.2)).calls I.x.o)
    let D := ((range (3 + 5)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length)) ++
      (Q.flatMap (fun y => (evH I.o (F.at' y.1) y.2.1 (sp y) []).own I.o (F.at' y.1) 4094 y.2.1 ++ (sp y).flatMap (·.calls I.o c.d 1)) ++ (Q.flatMap (fun y => cal (S := N y.1) (cs y.1) (Z y.1) I (tb y.1) (X y)) ++ Ds))
    let E := rt I.x.o (cE c 9) D
    (∀ y ∈ Q, Dec (cs y.1) (Z y.1) (tb y.1) (X y) G) ∧ (∀ y ∈ Q, ∀ w, (3, w) ∈ X y → (cs y.1).DecSK G (w ∘ (sv (W (idx l y.1)).pin).hm.c) (ts y.1 w)) ∧ ∀ Sh Bx, Sm Bx → let lz := ls.map fun x => (cutG x).1; let BL := laneB I.o q Sh Bx (lblks I.o c.P lz ch); let As := fun r => (Ak.filter (idx l ·.1 = r)).map (·.2)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o c.P q (q.lim BL) Sh lz ch s.2.1 ∧ BrkD c.nt c.chid c.chid QuadByteHash.p12 (if Q = [] then [] else D)
      ((∃ y ∈ Q, KeyHit I E ∨ LostC (S := N y.1) (cs y.1) (Z y.1) (X y)) ∨ (∃ y ∈ Q, LostP c.nt c.chid ((gy y.1).n, hdr I.o (gy y.1) true (anc I.o y.2.1) (opens I.o (F.at' y.1) y.2.1) (st y.2.2).tail) (ob y)) ∨
      NestKS (fun r => Dn r ptr pa st (As r)) (fun r => (W r).c.UnitsS (n r) (As r)) (fun Y => ∃ R0, ∀ R ≥ R0, DevX cy h A sg ch D Q (fun y => (sp y).flatMap (·.base)) (Y ∘ idx l) R)
        ((range (l.length + 1)).filter (!kc ·)) fun _ => [])) := by
  obtain ⟨o, r⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨k, a, c, c', n, Dn, d, e⟩ := rec_all o; refine ⟨k, ?_⟩; intro h cs W I c0 F A kc cy gy Z N Γ
  have row := fun {p : Ln3 σ τ ρ → Bool} (r : (b :: l).all (fun x => !isC ex x || p x) = true) t (i : cy t = true) => (Bool.or_eq_true_iff.1 (all_eq_true.1 r _ (row_mem b l (idx l t)))).resolve_left (by rw [show isC ex _ = true from i]; nofun)
  have rb := fun t i => (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (row r t i)).2).1
  have r := fun t i => by simpa only [Bool.and_eq_true] using (Bool.and_eq_true_iff.1 (row r t i)).1
  have tp := fun t i => by simpa only [Bool.and_eq_true, decide_eq_true_eq, cons.injEq] using row (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).1).2 t i
  have s3 := fun t i => (of_decide_eq_true (Bool.and_eq_true_iff.1 (row (Bool.and_eq_true_iff.1 o).2 t i)).2).1
  refine ⟨a, fun t i => ⟨(c t i).1, Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨(c t i).1, (r t i).1.1⟩, (r t i).1.2⟩, rb t i⟩, (c t i).2⟩, c', n, Dn, d, fun G ak as => (e G ak as).imp fun tb e => e.imp fun ts e ptr pa st Ck ck ln v0 sub must ls ch s Ak Q0 ac Cs hs sm u => ?_⟩
  choose! X x using fun y (v : y ∈ Q0.filter (cy ·.1)) => have v' := mem_filter.1 v; CommitFirst.treeN (S := N y.1) (r := gy y.1) (r y.1 v'.2).1.1 (r y.1 v'.2).1.2 sm (tp y.1 v'.2).2.2.2.1 (r y.1 v'.2).2
    (Bool.and_eq_true_iff.1 ((Bool.or_eq_true_iff.1 (ac.cy y v'.1)).resolve_left (by rw [v'.2]; nofun))).2 (u y v)
  exact ⟨X, fun y v => (x y v).2, e ptr pa st Ck _ ck ln v0 sub must ls ch s Ak Q0 ac X fun y v => ⟨by rw [show F.at' y.1 = (cs y.1).P from (next_el h y.1).2.2.1]; exact (x y v).1.1, fun _ j => ((x y v).1.2.1 _ j).2 (s3 _ (mem_filter.1 v).2)⟩⟩
#print axioms fc_chainN
end CompiledCircuits.Cfg
