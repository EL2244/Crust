import LedgerRules.DeviceExactCut
import LedgerRules.ServiceFreeDevice
/-! uRows_one on trees of ROWS (no log of the rows' slice), with no premise on the service: the end to chain. -/
set_option maxRecDepth 20000
set_option autoImplicit false
namespace CompiledCircuits.PaymentCircuits
variable [S : Shp]
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows CompiledCircuits.Cfg CompiledCircuits.BlakeRowVerifier
open TowerProofs.SqueezeOracle (okD)
def Tree0 (c : CompiledCircuits.Cfg) (z : Fs) (l : List (ℕ × Asg)) (G : Lg) (y : Leaf.Dg) : Prop := (∀ x ∈ l, (x.1 ∈ ids ∧ Rows z.b z.d.xb x.1 x.2) ∧ (x.1 = 1 ∨ x.1 = 5 → Logs G x.2)) ∧ Links (l.map (ob c z.b z.d.f true)) ∧ ∃ w, (65, w) ∈ l ∧ y = Leaf.d4 w 169
theorem Tree0.logs {c z l G y} (t : Tree0 c z l G y) : Tree c z l G (logR (l.flatMap fun x => ptsW (cap x.1) x.2)) y := ⟨fun x m => ⟨(t.1 x m).1, (t.1 x m).2, fun _ => gate_hy fun _ q => mem_flatMap.2 ⟨x, m, q⟩⟩, t.2⟩
/-- EufUReg on Tree0 -/
def EufTReg {cs : ℕ → CompiledCircuits.Cfg} (h : ∀ t, (cs 0).next (cs t) = true) (Z : ℕ → Fs) (g : ℕ → Rgy) (br : ℕ → Branch W4) : Prop :=
    let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12
    ∀ G : Lg, AllK c.chid G → ∃ tb : ℕ → ℕ → Asg → ℕ → ℕ → UInt64,
    ∀ ln v0 sub must, let n := cfBr (primL ln v0) sub must fun t => (cs (t - 1)).branch
    ∀ L cut Vf xs ch s, AcceptedUR I.o c.P (H0 cs) (schC cs) L (laneNet (primL ln v0) I.o n) (fun _ => cidH) cut g Vf br xs ch s → ∀ (Ds : Cs W4) (W : ℕ × Pack W4 × LedgerRules.Bytes → List (ℕ × Asg)),
    let Q := stamps F.at' (xs.map (·.2.2)) ch; let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs
    let ob := fun q : ℕ × Pack W4 × LedgerRules.Bytes => PaymentCircuits.pool (cs q.1) (Z q.1) I (W q); let sp := fun q => (ob q).flatMap (·.2.2); let rc := Q.flatMap fun q => rcs (Z q.1) (W q)
    let ev := fun q : ℕ × Pack W4 × LedgerRules.Bytes => (cut q.2.1.length q.2.2).2; let ws := fun q : ℕ × Pack W4 × LedgerRules.Bytes => [[(trE I.o (wsU I.o cidH (stmU I.o (F.at' q.1) cut q.2))).1]]
    let D := ((range (3 + 5)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length)) ++
      (Q.flatMap (fun q => LedgerRules.RecursiveRows.RecursiveSoundness.ownU I.o (F.at' q.1) cidH cut q.2 ++ (sp q).flatMap (·.calls I.o c.d 1)) ++
        (Q.flatMap (fun q => cal (cs q.1) (Z q.1) I (tb q.1) (W q)) ++ Ds)); let E := CachedHistory.rt I.x.o (cE c 9) D
    (∀ a ∈ Ds, domD a) → (∀ q ∈ Q, Tree0 (cs q.1) (Z q.1) (W q) G (digest I.o (g q.1) true (anc I.o q.2.1) (ws q) (ev q)) ∧ ∀ w, (3, w) ∈ W q → Svc (cs q.1) (Z q.1).e I E w) →
    (∀ q ∈ Q, PaymentCircuits.Dec (cs q.1) (Z q.1) (tb q.1) (W q) G) ∧ (∀ q ∈ Q, ∀ x ∈ rcs (Z q.1) (W q), rrU (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 (logR ((W q).flatMap fun x => ptsW (cap x.1) x.2)) ∅ x.1 x.2 = true) ∧
    ∀ Sh Bx, Sm Bx → let lz := (xs.map (·.2.1)).map fun x => (cutG x).1; let BL := laneB I.o n Sh Bx (lblks I.o c.P lz ch)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) ((Fresh ch ∧ LaneSafe I.o c.P n (n.lim BL) Sh lz ch s.2.1) ∧ BrkD c.nt c.chid c.chid QuadByteHash.p12 D
      ((KeyHit I E ∨ ∃ q ∈ Q, LostC (cs q.1) (Z q.1) (W q)) ∨ (∃ q ∈ Q, LostP c.nt c.chid ((g q.1).n, hdr I.o (g q.1) true (anc I.o q.2.1) (ws q) (ev q)) (ob q)) ∨ ∀ B, Tg B → ∃ R0, ∀ R ≥ R0,
        EndCJ c.nt c.chid c.chid QuadByteHash.p12 c.P c.d (cs · |>.dial) (fun f y => (f, y.1) ∈ rc) ch s.1 B D vs Q (fun q => (sp q).flatMap (·.base)) R ⟨(dials h).base, (dials h).each⟩))
set_option maxHeartbeats 800000 in
open Classical in
attribute [local irreducible] rowU pinU phiU BlakeRowVerifier.Par.lay LostP LostC GoodFrame TwoLoose kA LedgerRules.RecursiveRows.RecursiveSoundness.Tied recOk blkW kept TreeR rdL PaymentCircuits.Tree PaymentCircuits.Dec cal Svc recs Links PaymentCircuits.pool AllK digest hdr FrameRows.trap RecU TowerProofs.SqueezeOracle.Good cidH oneOk okD EndJ Tree0 logR rrU
  TowerProofs.SlotPrograms.Prog.checkB LedgerRules.RecursiveRows.RecursiveSoundness.ownU TowerProofs.SlotPrograms.lane Rows LogsR CachedHistory.rt cE KeyHit OrBreak in
theorem recT_euf {cs : ℕ → CompiledCircuits.Cfg} (h : ∀ t, (cs 0).next (cs t) = true) {Z : ℕ → Fs} {ct : ℕ → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct} {g : ℕ → Rgy} {br} (k : ∀ t, (br t).cc = false ∧ (br t).par = (fam h QuadByteHash.p12).at' t) (o : ∀ t, rowU (cs t) (Z t) (ct t) (g t) = true) (rm : ∀ t u, (cs u).dial.p.room ≤ wideQuad (cs 0).P false (cs t).dQuad) : EufTReg h Z g br := by
  unfold EufTReg; intro I c F
  have r := fun t => (Bool.and_eq_true_iff.1 (rowU_ok (o t)).1).1; have r' := fun t => (rowU_ok (o t)).2
  have d : ∀ t, (cs t).d = c.d := fun t => by have := h t; simp only [Cfg.next, Bool.and_eq_true, decide_eq_true_eq, cons.injEq] at this; exact this.2.2.2.2.2.2.2.2.1
  have n := fun t => (next_el h t).2.2; have p : ∀ t, (cs t).P = F.at' t := fun t => (n t).1.symm
  intro G ak
  choose tb gd using fun t => goodU (r t) (next_el h t).2.1 (G := G) (by rw [show (cs t).chid = _ from (n t).2.2.2.2.1]; exact ak)
  refine ⟨tb, fun ln v0 sub must L cut Vf xs ch s ac Ds W => ?_⟩
  intro Q vs as ob sp rc ev ws D E wd e; replace ac := ac.u k
  have ac' := AcceptedU.split (F := F) ac; have nd := ac'.1.toNode; have tr := fun q u => (e q u).1.logs; replace gd := fun q u => gd _ _ _ _ (tr q u)
  have t2 : ∀ {l : Cs W4}, T2 l → ∀ c ∈ l, domD c := fun u c m => .inl (by have := u c m; omega)
  refine ⟨fun q u => (gd q u).1.1, fun q u => forall_mem_flatMap.2 fun x m => forall_mem_map.2 fun z v => (by
    have t := tr q u; unfold PaymentCircuits.Tree at t; obtain ⟨m, i⟩ := mem_filter.1 m; replace i := of_decide_eq_true i; have t := t.1 x m
    rw [← (n q.1).2.2.2.1, ← (n q.1).2.2.2.2.1]; exact rows_rr (I := (cs q.1).instQ (next_el h q.1).2.1 (cs q.1).chid QuadByteHash.p12) rfl logR_gr i ((parts (r q.1)).2.2 _ t.1.1) t.1.2 (t.2.2 i) z v), fun Sh Bx sx => (span_lane h br_ok (net_run _ _ _ ac'.2.1) Sh Bx sx).imp fun v => ⟨v, brkD (dom_all (k := dials h) nd (Q := ([] : List Empty)) (e := nofun) (Pt := nofun) (p := nofun) (st := nofun)
    (forall_mem_append.2 ⟨forall_mem_flatMap.2 fun _ _ => t2 (forall_mem_append.2 ⟨ownU_t2 _ _ _ _ _, forall_mem_flatMap.2 fun s _ => st_t2 s⟩), forall_mem_append.2 ⟨forall_mem_flatMap.2 fun q u a v => ?_,
      wd⟩⟩)) fun nc => Classical.or_iff_not_imp_left.2 fun bad => Classical.or_iff_not_imp_left.2 fun nl B tg => ?_⟩⟩
  · have := (gd q u).1.2.1; rw [(inst_eq h _).1] at this; exact (this a v).elim (fun _ => .inl (by omega)) fun w => (w a (.head _)).imp_left (by omega)
  have s1 : ∀ t, ancsC I.o (F.at' t) as ⊆ D ∧ filesCQuad I.o false (setOf (F.at' t) false vs) ((F.at' t).x vs.length) ⊆ D := fun _ => append_subset.1 fun _ u => mem_append_left _ (mem_append_right _ u)
  have s0 : ∀ j < 3 + 5, ca (emp I.o j) (emp I.o j) ∈ D := fun j u => mem_append_left _ (mem_append_left _ (mem_map_of_mem (mem_range.2 u)))
  have cm := fun t => p t ▸ (parts (r t)).1.2.2.1; have wd := fun t => fitD (k := dials h) nd (rm t)
  refine ((node_J (sg := fun _ _ => false) (lk := fun _ _ => true) (cv := I.cv) (re := I.real) (rr := fun _ l u => (l, u) ∈ rc) (dials h) tg (parts (r 0)).1.2.1 ob _ (fun t => (r' t).2.1) (fun q => ?_) ac (fun t => by rw [(cons.inj (r' t).1).1]; exact S.ok.1.2) nc s0
    (fun t => ⟨(s1 t).1, (s1 t).2, wd t, cm t⟩) (fun _ _ _ _ m => of_decide_eq_true m) fun q u _ => ?_).2.resolve_left nl)
  · rw [← (n q.1).2.2.2.1, ← (n q.1).2.2.2.2.1]; unfold ob PaymentCircuits.pool; exact tied
  have j := (gd q u).2; rw [(inst_eq h _).1, (inst_eq h _).2, p, d] at j
  clear gd
  obtain ⟨j1, j2, j3, j4, j5⟩ := (j D vs as (fun _ _ => false) (fun l u => (l, u) ∈ rc) nc (nc_x (nc.mono rt_sub) fun v => bad (.inl v)) (fun _ v => mem_append_right _ (mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨q, u, v⟩))))
    ⟨F.ok _, (node_ctx (k := dials h) nd q.1).1, (s1 _).1, (s1 _).2, s0, wd _, cm _, (dials h).base.2⟩ (e q u).2
    fun x a i z v => decide_eq_true (mem_flatMap.2 ⟨q, u, mem_flatMap.2 ⟨x, mem_filter.2 ⟨a, decide_eq_true i⟩, mem_map_of_mem v⟩⟩)).resolve_left fun v => bad (.inr ⟨q, u, v⟩)
  exact ⟨(r' q.1).2.1 ▸ j1, j2, j3, j4, j5, fun _ v => mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨q, u, v⟩))⟩
/-- OneUReg on Tree0; G also holds the real calls of each hv, Ds are the calls of its decoded table (bounds for AllK, AllSK: AllUReg) -/
def AllOReg {cs : ℕ → CompiledCircuits.Cfg} (h : ∀ t, (cs 0).next (cs t) = true) (Z : ℕ → Fs) (g : ℕ → Rgy) (br : ℕ → Branch W4) (A : Table W4) (L : Lim) (sv : ℕ → AdQ) : Prop :=
    let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12
    ∀ G : Lg, AllK c.chid G → AllSK c.chid G → ∃ (tb : ℕ → ℕ → Asg → ℕ → ℕ → UInt64) (ts : ℕ → Asg → _),
    ∀ ln v0 sub must, let n := cfBr (primL ln v0) sub must fun t => (cs (t - 1)).branch
    ∀ st Vf xs ch s, let cut := cutU st; AcceptedUR I.o c.P (H0 cs) (schC cs) (fun _ => L) (laneNet (primL ln v0) I.o n) (fun _ => cidH) cut g Vf br xs ch s → ∀ (W : ℕ × Pack W4 × LedgerRules.Bytes → List (ℕ × Asg)),
    let Q := stamps F.at' (xs.map (·.2.2)) ch; let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs
    let ob := fun q : ℕ × Pack W4 × LedgerRules.Bytes => PaymentCircuits.pool (cs q.1) (Z q.1) I (W q); let sp := fun q => (ob q).flatMap (·.2.2); let rc := Q.flatMap fun q => rcs (Z q.1) (W q)
    let ev := fun q : ℕ × Pack W4 × LedgerRules.Bytes => (cut q.2.1.length q.2.2).2; let ws := fun q : ℕ × Pack W4 × LedgerRules.Bytes => [[(trE I.o (wsU I.o cidH (stmU I.o (F.at' q.1) cut q.2))).1]]
    let Ds := Q.flatMap fun q => ((W q).filter (·.1 = 3)).flatMap fun x => CachedHistory.rt I.x.o ChildRows.KA0 (((cs q.1).tabSv (ts q.1 x.2)).calls I.x.o)
    let D := ((range (3 + 5)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length)) ++
      (Q.flatMap (fun q => LedgerRules.RecursiveRows.RecursiveSoundness.ownU I.o (F.at' q.1) cidH cut q.2 ++ (sp q).flatMap (·.calls I.o c.d 1)) ++
        (Q.flatMap (fun q => cal (cs q.1) (Z q.1) I (tb q.1) (W q)) ++ Ds)); let E := CachedHistory.rt I.x.o (cE c 9) D
    (∀ q ∈ Q, Tree0 (cs q.1) (Z q.1) (W q) G (digest I.o (g q.1) true (anc I.o q.2.1) (ws q) (ev q)) ∧ ∀ w, (3, w) ∈ W q → PaymentCircuits.Logs G w) →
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
attribute [local irreducible] EndJ DevicePress.EndD DevicePress.TiedBase OrBreak LostP LostC KeyHit Svc PaymentCircuits.Dec BlakeRowVerifier.rrU AllK AllSK DecSK tabSv rowU uRows rowsOk tabOk BlakeRowVerifier.cidH svOk PaymentCircuits.Rows PaymentCircuits.Logs CachedHistory.rt cE in
theorem uRows_all {σ τ ρ : Type} {b : Ln3 σ τ ρ} {l ex m cap cbLn L z ct} {sv : TowerProofs.Rows.D → AdQ} (o : (uRows b l ex m cap cbLn L z ct && (b :: l).all fun x => svOk x.2.1.c (z x.2.1.pin) (sv x.2.1.pin)) = true) : let p := fun t => (rw b l (idx l t)).pin
    ∃ k : tabOk b l = true, AllOReg (tab_el k) (z <| p ·) (rgU <| p ·) (brAt b l ex) (tableOf b l ex m cap) L (sv <| p ·) := by
  obtain ⟨o, r⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨⟨ro, -⟩, k, -, y, ru, rm, -⟩ := uRows_ok o; have h := tab_el k; have e := recT_euf h (fun t => ⟨(y t).2.2.1.2.1, (y t).2.1⟩) ru rm
  replace r := fun t => svc (c := cfg b l t) (next_el h t).2.1 (all_eq_true.1 r _ (row_mem b l (idx l t)))
  refine ⟨k, ?_⟩; unfold EufTReg at e; unfold AllOReg
  refine fun G ak as => ?_
  obtain ⟨tb, e⟩ := e G ak; choose ts gs using fun t => (r t).2 G (by rw [(next_el h t).2.2.2.2.2.2.1]; exact as)
  refine ⟨tb, ts, fun ln v0 sub must st Vf xs ch s u W => ?_⟩
  intro Q vs as ob sp rc ev ws Ds D E t
  replace gs := fun t w => by have := gs t w; rw [(inst_eq h _).1, (inst_eq h _).2] at this; exact this
  have j := fun q u w v => (gs _ w).2 ((t q u).1.1 (3, w) v).1.2 ((t q u).2 w v)
  obtain ⟨e1, e2, e⟩ := e ln v0 sub must _ _ Vf xs ch s u Ds W (forall_mem_flatMap.2 fun q _ => forall_mem_flatMap.2 fun x _ => (gs _ _).1) fun q u => ⟨(t q u).1, fun w v => (j q u w v).2 _ fun _ i =>
    mem_append_right _ (mem_append_right _ (mem_append_right _ (mem_flatMap.2 ⟨q, u, mem_flatMap.2 ⟨_, mem_filter.2 ⟨v, rfl⟩, i⟩⟩)))⟩
  exact ⟨fun q u w v => (j q u w v).1, e1, e2, fun Sh Bx sx => (e Sh Bx sx).imp fun ⟨v, e⟩ => ⟨v, OrBreak.imp e (.imp_right (.imp_right fun e B tg => (e B tg).imp fun _ e R i => ⟨tiedU ro fun t => (next_el h t).2.2.1,
    (e R i).2.imp fun _ w => ⟨w.1, fun n q => w.2 n [] q fun _ => v.1, (w.2 ⟨[], []⟩ [] ⟨nofun, nofun⟩ fun _ => v.1).dev (e R i).1 v.1⟩⟩))⟩⟩
#print axioms uRows_all
end CompiledCircuits.Cfg
