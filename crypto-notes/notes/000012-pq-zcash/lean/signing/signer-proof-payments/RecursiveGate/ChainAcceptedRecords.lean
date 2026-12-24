import RecursiveGate.ChainVerifier
import LedgerRules.ServiceFreeRows
/-! uRows_all from raw blocks and the compiled verifier, on one set Cs of real calls. Records are accepted lines on the tables' real calls. -/
set_option maxRecDepth 20000
set_option autoImplicit false
namespace CompiledCircuits.PaymentCircuits
variable [S : Shp]
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows CompiledCircuits.Cfg CompiledCircuits.BlakeRowVerifier
/-- AllOReg with the trees given by JOIN -/
def ChainOReg {cs : ℕ → CompiledCircuits.Cfg} (h : ∀ t, (cs 0).next (cs t) = true) (Z : ℕ → Fs) (ct : ℕ → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct) (g : ℕ → Rgy) (br : ℕ → Branch W4) (A : Table W4) (L : Lim) (sv : ℕ → AdQ) (ad : ℕ → ℕ → RecursiveVerifier.NodeText.S → GenericNodeText.AdC) : Prop :=
    let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12; let Γ := fun t => RecursiveGate.NodeGate.gtH (cs t) (Z t) (ct t) (ad t) (decW (g t).key)
    (∀ t, RecursiveGate.NodeGate.gateU (cs t) (Z t) (ct t) (ad t) (g t) = true) ∧ ∀ G : Lg, AllK c.chid G → AllSK c.chid G → ∃ (tb : ℕ → ℕ → Asg → ℕ → ℕ → UInt64) (ts : ℕ → Asg → _),
    ∀ ln v0 sub must, let n := cfBr (primL ln v0) sub must fun t => (cs (t - 1)).branch
    ∀ st xs ch s, let cut := cutU st; AcceptedUR I.o c.P (H0 cs) (schC cs) (fun _ => L) (laneNet (primL ln v0) I.o n) (fun _ => cidH) cut g (Γ · |>.Vf) br xs ch s →
    let Q := stamps F.at' (xs.map (·.2.2)) ch; let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs
    let ev := fun q : ℕ × Pack W4 × LedgerRules.Bytes => (cut q.2.1.length q.2.2).2; let ws := fun q : ℕ × Pack W4 × LedgerRules.Bytes => [[(trE I.o (wsU I.o cidH (stmU I.o (F.at' q.1) cut q.2))).1]]
    ∀ Cs, RecursiveGate.Same Cs G → let Bl := RecursiveGate.WB realC Cs; let M := fun q : ℕ × Pack W4 × LedgerRules.Bytes => (Γ q.1).nmW (g q.1) I.o (anc I.o q.2.1) (ws q) (ev q); (∀ q ∈ Q, (Γ q.1).Loc ((Γ q.1).Blocks Cs) Bl (M q).2 (M q).1) →
    ∃ W : ℕ × Pack W4 × LedgerRules.Bytes → List (ℕ × Asg), (∀ q ∈ Q, (Γ q.1).Lists ((Γ q.1).Blocks Cs) Bl (M q).1 (W q)) ∧
    let ob := fun q : ℕ × Pack W4 × LedgerRules.Bytes => PaymentCircuits.pool (cs q.1) (Z q.1) I (W q); let sp := fun q => (ob q).flatMap (·.2.2); let rc := Q.flatMap fun q => rcs (Z q.1) (W q)
    let Ds := Q.flatMap fun q => ((W q).filter (·.1 = 3)).flatMap fun x => CachedHistory.rt I.x.o ChildRows.KA0 (((cs q.1).tabSv (ts q.1 x.2)).calls I.x.o)
    let D := ((range (3 + 5)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length)) ++
      (Q.flatMap (fun q => LedgerRules.RecursiveRows.RecursiveSoundness.ownU I.o (F.at' q.1) cidH cut q.2 ++ (sp q).flatMap (·.calls I.o c.d 1)) ++
        (Q.flatMap (fun q => cal (cs q.1) (Z q.1) I (tb q.1) (W q)) ++ Ds)); let E := CachedHistory.rt I.x.o (cE c 9) D
    (∀ q ∈ Q, ∀ w, (3, w) ∈ W q → (cs q.1).DecSK G (w ∘ (sv q.1).hm.c) (ts q.1 w)) ∧ (∀ q ∈ Q, PaymentCircuits.Dec (cs q.1) (Z q.1) (tb q.1) (W q) G) ∧ (∀ q ∈ Q, ∀ x ∈ rcs (Z q.1) (W q), rrU (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 (logR ((W q).flatMap fun x => ptsW (cap x.1) x.2)) ∅ x.1 x.2 = true) ∧
    ∀ Sh Bx, Sm Bx → let lz := (xs.map (·.2.1)).map fun x => (cutG x).1; let BL := laneB I.o n Sh Bx (lblks I.o c.P lz ch)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) ((Fresh ch ∧ LaneSafe I.o c.P n (n.lim BL) Sh lz ch s.2.1) ∧ BrkD c.nt c.chid c.chid QuadByteHash.p12 D
      ((KeyHit I E ∨ ∃ q ∈ Q, LostC (cs q.1) (Z q.1) (W q)) ∨ (∃ q ∈ Q, LostP c.nt c.chid ((g q.1).n, hdr I.o (g q.1) true (anc I.o q.2.1) (ws q) (ev q)) (ob q)) ∨ ∀ B, Tg B → ∃ R0, ∀ R ≥ R0,
        let FR := famQ (v := fun t => { (cs t).dial with R := R }) c.nt c.chid c.chid QuadByteHash.p12 c.d ⟨(dials h).base, (dials h).each⟩; let C := B ++ D.filter (ledgerTag ·.1); let en := fun a : LedgerRules.Safe.Call W4 => lanesQuad c.chid a.1 a.2
        DevicePress.TiedBase FR.boxed A c.d 1 ∧ ∃ V, (∀ u ∈ V, ∃ q ∈ Q, ∃ x w rows, RecursiveSoundness.Got I.o (F.at' q.1) (cs q.1).dQuad (cs q.1).m vs ((sp q).flatMap (·.base)) R x w rows ∧ u = (q.1, .v x, .v [] { w with hist := rows })) ∧
        let Row := fun f (y : W4 × W4) => (f, y.1) ∈ rc; (∀ hon : Hon W4, hon.Ok c.d FR → EndJ c.nt c.chid c.d Row C FR V ch hon [] QuadByteHash.p12 en) ∧ DevicePress.EndD c.nt c.chid c.d FR ch Row C V QuadByteHash.p12 en))
end CompiledCircuits.PaymentCircuits
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows.RecursiveSoundness CompiledCircuits.PaymentCircuits List
variable {σ τ ρ : Type} {b : Ln3 σ τ ρ} {l ex m cap cbLn L z ct} {sv : TowerProofs.Rows.D → AdQ} {ad : TowerProofs.Rows.D → ℕ → RecursiveVerifier.NodeText.S → GenericNodeText.AdC}
attribute [local irreducible] OrBreak PaymentCircuits.Dec BlakeRowVerifier.rrU PaymentCircuits.Rows AllK AllSK DecSK tabSv TowerProofs.SqueezeOracle.okD TowerProofs.SqueezeOracle.Good uRows tabOk BlakeRowVerifier.cidH BlakeRowVerifier.Par.lay checkSv PaymentCircuits.Logs cE RecursiveGate.Gt.ok RecursiveGate.Gt.Loc RecursiveGate.Gt.Lists RecursiveGate.Gt.nmW RecursiveGate.Gt.Vf RecursiveGate.RootCheck.topB RecursiveGate.NodeGate.fitB MaskedVerifierText.firstOk IndexedVerifierText.firstOk RecursiveGate.RootCheck.rootB RecursiveGate.RootCheck.rgy
  LedgerRules.RecursiveRows.digest formU FrameRows.kA in
theorem recU_chainO (o : allU b l ex m cap cbLn L z ct sv ad = true) : let p := fun t => (rw b l (idx l t)).pin
    ∃ k : tabOk b l = true, ChainOReg (tab_el k) (z <| p ·) (ct <| p ·) (rgU <| p ·) (brAt b l ex) (tableOf b l ex m cap) L (sv <| p ·) (ad <| p ·) := by
  obtain ⟨o, r⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨k, a⟩ := uRows_all o; obtain ⟨-, _, -, -, -, -, ac⟩ := uRows_ok (Bool.and_eq_true_iff.1 o).1
  replace r := fun t => all_eq_true.1 r _ (row_mem b l (idx l t)); have g := fun t => by simpa only [Bool.and_eq_true] using (Bool.and_eq_true_iff.1 (r t)).1
  have s3 := fun t => (of_decide_eq_true (Bool.and_eq_true_iff.1 (all_eq_true.1 (Bool.and_eq_true_iff.1 o).2 _ (row_mem b l (idx l t)))).2).1
  refine ⟨k, ?_⟩; unfold AllOReg at a; unfold ChainOReg; intro I c F Γ
  refine ⟨r, fun G ak as => ?_⟩
  refine (a G ak as).imp fun tb e => e.imp fun ts e ln v0 sub must st xs ch s u => ?_
  intro Q vs as ev ws Cs sm Bl M v; have n := (AcceptedU.split (F := F) (ac _ _ _ _ _ _ _ _ _ u)).2.2
  choose! X x using fun q (i : q ∈ Q) => RecursiveGate.NodeGate.treeG (g q.1).1.1 (g q.1).1.2 rfl (g q.1).2 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (n q i)).2).2 (v q i)
  exact ⟨X, fun q i => (x q i).2, e ln v0 sub must st _ xs ch s u X fun q i => ⟨⟨fun y m => ⟨((x q i).1.1.1 y m).1, fun j => (x q i).1.1.logs sm m (by rcases j with j | j <;> rw [j]; rfl)⟩, (x q i).1.1.2, (x q i).1.2⟩, fun _ j => (x q i).1.1.logs sm j (s3 0)⟩⟩
#print axioms recU_chainO
end CompiledCircuits.Cfg
