import LedgerRules.BranchPinTest
import SignerRow.DeviceJoin
import RecursiveNode.EvidenceCut
/-! THE END: one test on the branch table, THE row node with the exact cut, the ledger, presses and screens. -/
set_option maxRecDepth 20000
set_option autoImplicit false
namespace CompiledCircuits.PaymentCircuits
variable [S : Shp]
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows CompiledCircuits.Cfg CompiledCircuits.BlakeRowVerifier
open TowerProofs.SqueezeOracle (okD)
/-- EndUReg under checkRow at the records br, st = the blob behind a slot; the same V units give EndX (runs), EndS (permits, screens) and EndOne (releases), whose TiedBase holds at the table A -/
def DevUReg {cs : ℕ → CompiledCircuits.Cfg} (h : ∀ t, (cs 0).next (cs t) = true) (Z : ℕ → Fs) (ct : ℕ → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct) (g : ℕ → Rgy) (br : ℕ → Branch W4) (A : Table W4) (L : Lim) : Prop :=
    let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12
    (∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllK c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧ (okD (pinU cidH) c.nt c.chid 332 = true ∧ ∀ j < 15, ((pinU cidH).at (phiU cidH j).1).lay = true) ∧
    ∀ G : Lg, AllK c.chid G → ∃ tb : ℕ → ℕ → Asg → ℕ → ℕ → UInt64, ∀ (ι : Type) (ks : ι → Leaf.Dg × Leaf.Dg) U Lk (D0 DR : Finset TowerProofs.SqueezeOracle.Ent), GoodX ks U Lk (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 D0 DR → ∃ y : W4 × W4 → ℕ → TowerField.K,
    ∀ ln v0 sub must, let n := cfBr (primL ln v0) sub must fun t => (cs (t - 1)).branch
    ∀ st Vf xs ch s, let cut := cutU st; AcceptedUR I.o c.P (H0 cs) (schC cs) (fun _ => L) (laneNet (primL ln v0) I.o n) (fun _ => cidH) cut g Vf br xs ch s → ∀ (Ds : Cs W4) (X : ℕ × Pack W4 × LedgerRules.Bytes → List (ℕ × Asg)),
    let Q := stamps F.at' (xs.map (·.2.2)) ch; let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs
    let W := fun q : ℕ × Pack W4 × LedgerRules.Bytes => rdL (Z q.1) (ct q.1) (X q); let ob := fun q => PaymentCircuits.pool (cs q.1) (Z q.1) I (W q); let sp := fun q => (ob q).flatMap (·.2.2); let rc := Q.flatMap fun q => rcs (Z q.1) (W q)
    let ev := fun q : ℕ × Pack W4 × LedgerRules.Bytes => (cut q.2.1.length q.2.2).2; let ws := fun q : ℕ × Pack W4 × LedgerRules.Bytes => [[(trE I.o (wsU I.o cidH (stmU I.o (F.at' q.1) cut q.2))).1]]
    let D := ((range (3 + 5)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length)) ++
      (Q.flatMap (fun q => ownU I.o (F.at' q.1) cidH cut q.2 ++ (sp q).flatMap (·.calls I.o c.d 1)) ++
        (Q.flatMap (fun q => cal (cs q.1) (Z q.1) I (tb q.1) (W q)) ++ (rc.flatMap (fun x => let z := rdX 332 (y x); [tkC z.1, (202, [z.2, LedgerRules.RecursiveRows.hc I.o (tkC z.1)])]) ++ Ds))); let E := CachedHistory.rt I.x.o (cE c 9) D; let Row := RowU fun l u z => (l, u) ∈ rc ∧ z = rdX 332 (y (l, u))
    (∀ a ∈ Ds, domD a) → (∀ q ∈ Q, TreeR (cs q.1) (Z q.1) (X q) G D0 (digest I.o (g q.1) true (anc I.o q.2.1) (ws q) (ev q)) ∧ ∀ w, (3, w) ∈ W q → Svc (cs q.1) (Z q.1).e I E w) →
    (∀ q ∈ Q, PaymentCircuits.Dec (cs q.1) (Z q.1) (tb q.1) (W q) G) ∧ (∀ x ∈ rc, RecU (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 D0 DR x.1 x.2 (y x)) ∧
    ∀ Sh Bx, Sm Bx → let lz := (xs.map (·.2.1)).map fun x => (cutG x).1; let BL := laneB I.o n Sh Bx (lblks I.o c.P lz ch)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) ((Fresh ch ∧ LaneSafe I.o c.P n (n.lim BL) Sh lz ch s.2.1) ∧ BrkD c.nt c.chid c.chid QuadByteHash.p12 D
      ((KeyHit I E ∨ ∃ q ∈ Q, LostC (cs q.1) (Z q.1) (W q)) ∨ (∃ q ∈ Q, LostP c.nt c.chid ((g q.1).n, hdr I.o (g q.1) true (anc I.o q.2.1) (ws q) (ev q)) (ob q)) ∨ ∀ B, Tg B → ∃ R0, ∀ R ≥ R0,
        let FR := famQ (v := fun t => { (cs t).dial with R := R }) c.nt c.chid c.chid QuadByteHash.p12 c.d ⟨(dials h).base, (dials h).each⟩; let C := B ++ D.filter (ledgerTag ·.1); let en := fun a : LedgerRules.Safe.Call W4 => lanesQuad c.chid a.1 a.2
        DevicePress.TiedBase FR.boxed A c.d 1 ∧ ∃ V, (∀ u ∈ V, ∃ q ∈ Q, ∃ x w rows, RecursiveSoundness.Got I.o (F.at' q.1) (cs q.1).dQuad (cs q.1).m vs ((sp q).flatMap (·.base)) R x w rows ∧ u = (q.1, .v x, .v [] { w with hist := rows })) ∧
        ∀ a, (∀ hon : Hon W4, hon.Ok c.d FR → EndX c.nt c.chid c.d Row C FR V ch hon a (Shut ks U Lk) QuadByteHash.p12 en) ∧ (∀ Rd, DevicePress.EndS (R := Rd) c.nt c.chid c.d FR ch a (Shut ks U Lk) C V QuadByteHash.p12 en) ∧
          DevicePress.EndOne FR c.d ks c.nt c.chid ch a U Lk C V QuadByteHash.p12 en))
end CompiledCircuits.PaymentCircuits
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows.RecursiveSoundness CompiledCircuits.PaymentCircuits
attribute [local irreducible] EndX DevicePress.EndS DevicePress.EndOne DevicePress.TiedBase OrBreak LostP LostC KeyHit TreeR Svc PaymentCircuits.Dec BlakeRowVerifier.RecU Shut GoodX AllK TowerProofs.SqueezeOracle.okD rowU uRows rowsOk tabOk BlakeRowVerifier.cidH BlakeRowVerifier.Par.lay in
theorem recU_dev {σ τ ρ : Type} {b : Ln3 σ τ ρ} {l ex m cap cbLn L z ct} (o : uRows b l ex m cap cbLn L z ct = true) : let p := fun t => (rw b l (idx l t)).pin
    ∃ k : tabOk b l = true, DevUReg (tab_el k) (z <| p ·) (ct <| p ·) (rgU <| p ·) (brAt b l ex) (tableOf b l ex m cap) L := by
  obtain ⟨⟨ro, -⟩, k, -, -, r, rm, ac⟩ := uRows_ok o
  have e := recU_end (tab_el k) r rm; unfold EndUReg at e; refine ⟨k, ?_⟩; unfold DevUReg
  refine ⟨e.1, e.2.1, fun G a => (e.2.2 G a).imp fun tb e ι ks U Lk D0 DR go => (e ι ks U Lk D0 DR go).imp fun y e ln v0 sub must st Vf xs ch s u Ds X wd tr => ?_⟩
  obtain ⟨e1, e2, un, e⟩ := e ln v0 sub must _ _ Vf xs ch s (ac _ _ _ _ _ _ _ _ _ u) Ds X wd tr
  exact ⟨e1, e2, fun Sh Bx sx => (e Sh Bx sx).imp fun ⟨v, e⟩ => ⟨v, OrBreak.imp e (.imp_right (.imp_right fun e B tg => (e B tg).imp fun _ e R i => ⟨tiedU ro fun t => (next_el (tab_el k) t).2.2.1,
    (e R i).2.imp fun _ w => ⟨w.1, fun a => ⟨fun n q => w.2 n a q fun _ => v.1, (fun s => ⟨s, DevicePress.EndS.one s⟩) fun _ => (w.2 ⟨[], []⟩ a ⟨nofun, nofun⟩ fun _ => v.1).seen un (e R i).1 fun _ => v.1⟩⟩⟩))⟩⟩
#print axioms recU_dev
end CompiledCircuits.Cfg
