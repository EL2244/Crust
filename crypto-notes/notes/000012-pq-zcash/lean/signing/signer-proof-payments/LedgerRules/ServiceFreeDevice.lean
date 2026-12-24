import LedgerRules.DeviceEnd
import LedgerRules.ServiceChildTest
import ServiceChild.WitnessDecode
import ServiceChild.ServiceChild
/-! recU_dev with no premise on the service. -/
set_option maxRecDepth 20000
set_option autoImplicit false
namespace CompiledCircuits.PaymentCircuits
variable [S : Shp]
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows CompiledCircuits.Cfg CompiledCircuits.BlakeRowVerifier
open TowerProofs.SqueezeOracle (okD)
/-- DevUReg, where G also holds the real calls of each hv and Ds are the calls of its decoded table -/
def AllUReg {cs : ℕ → CompiledCircuits.Cfg} (h : ∀ t, (cs 0).next (cs t) = true) (Z : ℕ → Fs) (ct : ℕ → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct) (g : ℕ → Rgy) (br : ℕ → Branch W4) (A : Table W4) (L : Lim) (sv : ℕ → AdQ) : Prop :=
    let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12
    (∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllK c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧ (okD (pinU cidH) c.nt c.chid 332 = true ∧ ∀ j < 15, ((pinU cidH).at (phiU cidH j).1).lay = true) ∧ (∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllSK c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧
    ∀ G : Lg, AllK c.chid G → AllSK c.chid G → ∃ (tb : ℕ → ℕ → Asg → ℕ → ℕ → UInt64) (ts : ℕ → Asg → _), ∀ (ι : Type) (ks : ι → Leaf.Dg × Leaf.Dg) U Lk (D0 DR : Finset TowerProofs.SqueezeOracle.Ent), GoodX ks U Lk (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 D0 DR → ∃ y : W4 × W4 → ℕ → TowerField.K,
    ∀ ln v0 sub must, let n := cfBr (primL ln v0) sub must fun t => (cs (t - 1)).branch
    ∀ st Vf xs ch s, let cut := cutU st; AcceptedUR I.o c.P (H0 cs) (schC cs) (fun _ => L) (laneNet (primL ln v0) I.o n) (fun _ => cidH) cut g Vf br xs ch s → ∀ (X : ℕ × Pack W4 × LedgerRules.Bytes → List (ℕ × Asg)),
    let Q := stamps F.at' (xs.map (·.2.2)) ch; let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs
    let W := fun q : ℕ × Pack W4 × LedgerRules.Bytes => rdL (Z q.1) (ct q.1) (X q); let ob := fun q => PaymentCircuits.pool (cs q.1) (Z q.1) I (W q); let sp := fun q => (ob q).flatMap (·.2.2); let rc := Q.flatMap fun q => rcs (Z q.1) (W q)
    let ev := fun q : ℕ × Pack W4 × LedgerRules.Bytes => (cut q.2.1.length q.2.2).2; let ws := fun q : ℕ × Pack W4 × LedgerRules.Bytes => [[(trE I.o (wsU I.o cidH (stmU I.o (F.at' q.1) cut q.2))).1]]
    let Ds := Q.flatMap fun q => ((W q).filter (·.1 = 3)).flatMap fun x => CachedHistory.rt I.x.o ChildRows.KA0 (((cs q.1).tabSv (ts q.1 x.2)).calls I.x.o)
    let D := ((range (3 + 5)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length)) ++
      (Q.flatMap (fun q => ownU I.o (F.at' q.1) cidH cut q.2 ++ (sp q).flatMap (·.calls I.o c.d 1)) ++
        (Q.flatMap (fun q => cal (cs q.1) (Z q.1) I (tb q.1) (W q)) ++ (rc.flatMap (fun x => let z := rdX 332 (y x); [tkC z.1, (202, [z.2, LedgerRules.RecursiveRows.hc I.o (tkC z.1)])]) ++ Ds))); let E := CachedHistory.rt I.x.o (cE c 9) D; let Row := RowU fun l u z => (l, u) ∈ rc ∧ z = rdX 332 (y (l, u))
    (∀ q ∈ Q, TreeR (cs q.1) (Z q.1) (X q) G D0 (digest I.o (g q.1) true (anc I.o q.2.1) (ws q) (ev q)) ∧ ∀ w, (3, w) ∈ W q → PaymentCircuits.Logs G w) →
    (∀ q ∈ Q, ∀ w, (3, w) ∈ W q → (cs q.1).DecSK G (w ∘ (sv q.1).hm.c) (ts q.1 w)) ∧ (∀ q ∈ Q, PaymentCircuits.Dec (cs q.1) (Z q.1) (tb q.1) (W q) G) ∧ (∀ x ∈ rc, RecU (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 D0 DR x.1 x.2 (y x)) ∧
    ∀ Sh Bx, Sm Bx → let lz := (xs.map (·.2.1)).map fun x => (cutG x).1; let BL := laneB I.o n Sh Bx (lblks I.o c.P lz ch)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) ((Fresh ch ∧ LaneSafe I.o c.P n (n.lim BL) Sh lz ch s.2.1) ∧ BrkD c.nt c.chid c.chid QuadByteHash.p12 D
      ((KeyHit I E ∨ ∃ q ∈ Q, LostC (cs q.1) (Z q.1) (W q)) ∨ (∃ q ∈ Q, LostP c.nt c.chid ((g q.1).n, hdr I.o (g q.1) true (anc I.o q.2.1) (ws q) (ev q)) (ob q)) ∨ ∀ B, Tg B → ∃ R0, ∀ R ≥ R0,
        let FR := famQ (v := fun t => { (cs t).dial with R := R }) c.nt c.chid c.chid QuadByteHash.p12 c.d ⟨(dials h).base, (dials h).each⟩; let C := B ++ D.filter (ledgerTag ·.1); let en := fun a : LedgerRules.Safe.Call W4 => lanesQuad c.chid a.1 a.2
        DevicePress.TiedBase FR.boxed A c.d 1 ∧ ∃ V, (∀ u ∈ V, ∃ q ∈ Q, ∃ x w rows, RecursiveSoundness.Got I.o (F.at' q.1) (cs q.1).dQuad (cs q.1).m vs ((sp q).flatMap (·.base)) R x w rows ∧ u = (q.1, .v x, .v [] { w with hist := rows })) ∧
        ∀ a, (∀ hon : Hon W4, hon.Ok c.d FR → EndX c.nt c.chid c.d Row C FR V ch hon a (Shut ks U Lk) QuadByteHash.p12 en) ∧ (∀ Rd, DevicePress.EndS (R := Rd) c.nt c.chid c.d FR ch a (Shut ks U Lk) C V QuadByteHash.p12 en) ∧
          DevicePress.EndOne FR c.d ks c.nt c.chid ch a U Lk C V QuadByteHash.p12 en))
attribute [local irreducible] ServiceTables.checkAsk ServiceTables.okAll ServicePolyTest.omOk Rel.checkCL cE glueC DecSK Chains CachedHistory.rt CachedHistory.Kid in
theorem svc {c : Cfg} {z s} (n : c.ts = 1) (k : svOk c z s = true) : (∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllSK c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧ ∀ G, AllSK c.chid G → let I := c.instQ n c.chid QuadByteHash.p12; ∃ ts : Asg → _, ∀ w,
    let Y := CachedHistory.rt I.x.o ChildRows.KA0 ((c.tabSv (ts w)).calls I.x.o); (∀ a ∈ Y, domD a) ∧ (PaymentCircuits.Rows z.b z.d.xb 3 w → PaymentCircuits.Logs G w → c.DecSK G (w ∘ s.hm.c) (ts w) ∧ ∀ D, Y ⊆ D → Svc c z.e I (CachedHistory.rt I.x.o (cE c 9) D) w) := by
  obtain ⟨k, e⟩ := Bool.and_eq_true_iff.1 k; obtain ⟨e1, e2, e3, -⟩ := of_decide_eq_true e; have u := Bool.and_eq_true_iff.1 k
  refine ⟨fun _ l => TowerProofs.Ideal.rare _ (fun _ => id) fun A b => (TowerProofs.Ideal.PrC_empty ..).trans_le (ServiceTables.child_know (pk := c.chid) (Bool.and_eq_true_iff.1 u.1).2 ((ServicePolyTest.omOk_eq _).symm.trans u.2) l A b), fun G d => ?_⟩
  choose! ts t using fun w (r : PaymentCircuits.Rows z.b z.d.xb 3 w ∧ PaymentCircuits.Logs G w) => s_know n (h_nat true) k d w r.1.1 (fun j l => ⟨r.2 j l (r.1.2.1 j (e1 ▸ l)).1, (r.1.2.1 j (e1 ▸ l)).2⟩) r.1.2.2
  exact ⟨ts, fun w => ⟨fun a v => (svL_wf n _ a v).imp_left fun ⟨_, _, _, q⟩ => q ▸ ⟨.inr (by decide : 68 < 1044), (by decide : 1044 < 2 ^ 64)⟩, fun r g => (t w ⟨r, g⟩).imp_right fun y D v => by rw [Svc, e2, e3]; exact kid_rt y v⟩⟩
end CompiledCircuits.PaymentCircuits
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows.RecursiveSoundness CompiledCircuits.PaymentCircuits List
attribute [local irreducible] EndX DevicePress.EndS DevicePress.EndOne DevicePress.TiedBase OrBreak BrkD LostP LostC KeyHit TreeR Svc PaymentCircuits.Dec BlakeRowVerifier.RecU Shut GoodX AllK AllSK DecSK tabSv TowerProofs.SqueezeOracle.okD rowU uRows rowsOk tabOk BlakeRowVerifier.cidH BlakeRowVerifier.Par.lay svOk PaymentCircuits.Rows PaymentCircuits.Logs CachedHistory.rt cE recWide rdL in
theorem recU_all {σ τ ρ : Type} {b : Ln3 σ τ ρ} {l ex m cap cbLn L z ct} {sv : TowerProofs.Rows.D → AdQ} (o : (uRows b l ex m cap cbLn L z ct && (b :: l).all fun x => svOk x.2.1.c (z x.2.1.pin) (sv x.2.1.pin)) = true) : let p := fun t => (rw b l (idx l t)).pin
    ∃ k : tabOk b l = true, AllUReg (tab_el k) (z <| p ·) (ct <| p ·) (rgU <| p ·) (brAt b l ex) (tableOf b l ex m cap) L (sv <| p ·) := by
  obtain ⟨o, r⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨k, e⟩ := recU_dev o; obtain ⟨-, -, -, -, ru, -⟩ := uRows_ok o; have h := tab_el k
  replace r := fun t => svc (c := cfg b l t) (next_el h t).2.1 (all_eq_true.1 r _ (row_mem b l (idx l t)))
  refine ⟨k, ?_⟩; unfold DevUReg at e; unfold AllUReg
  refine ⟨e.1, e.2.1, (r 0).1, fun G ak as => ?_⟩
  obtain ⟨tb, e⟩ := e.2.2 G ak; choose ts gs using fun t => (r t).2 G (by rw [(next_el h t).2.2.2.2.2.2.1]; exact as)
  refine ⟨tb, ts, fun ι ks U Lk D0 DR go => (e ι ks U Lk D0 DR go).imp fun y e ln v0 sub must st Vf xs ch s u X => ?_⟩
  intro Q vs as W ob sp rc ev ws Ds D E Row t
  replace gs := fun t w => by have := gs t w; rw [(inst_eq h _).1, (inst_eq h _).2] at this; exact this
  have j := fun q u w v => (gs _ w).2 (((t q u).1.tree (rowU_ok (ru _)).1).2.1 (3, w) v).1.2 ((t q u).2 w v)
  exact ⟨fun q u w v => (j q u w v).1, e ln v0 sub must st Vf xs ch s u Ds X (forall_mem_flatMap.2 fun q _ => forall_mem_flatMap.2 fun x _ => (gs _ _).1) fun q u => ⟨(t q u).1, fun w v => (j q u w v).2 _ fun _ i =>
    mem_append_right _ (mem_append_right _ (mem_append_right _ (mem_append_right _ (mem_flatMap.2 ⟨q, u, mem_flatMap.2 ⟨_, mem_filter.2 ⟨v, rfl⟩, i⟩⟩))))⟩⟩
#print axioms recU_all
end CompiledCircuits.Cfg
