import LedgerRules.WideBlockTest
import LedgerRules.ClosedTestGood
import LedgerRules.SpanLaneNet
import LedgerRules.SpanUpgradeEnd
import LedgerRules.HistoryDepth
import SignerRow.TheftStep
/-! END with the 15 files checked: from raw blocks and linked ROWS to the ledger and to the presses of shut devices; across a schedule of dials. -/
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace CompiledCircuits.PaymentCircuits
variable [S : Shp]
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows CompiledCircuits.Cfg CompiledCircuits.BlakeRowVerifier
open TowerProofs.SqueezeOracle (okD)
set_option autoImplicit false
/-- THE TEST of one row: files z under the dials c and the registry g -/
def rowU (c : CompiledCircuits.Cfg) (z : Fs) (ct : ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct) (g : Rgy) : Bool := recWide c z ct (decW g.key) && ([g.n, g.rk + 2, g.top] = [hn 65, rk 65, 65] ∧ g.ka = kA ∧ okD (pinU cidH) c.nt c.chid 332 = true)
/-- the (label, u) in the row files of l -/
def rcs (z : Fs) (l : List (ℕ × Asg)) : List (W4 × W4) := (l.filter fun x => x.1 = 11 ∨ x.1 = 12).flatMap fun x => (recs z.d x.1 x.2).map (·.1)
/-- a keyed step of the service chain (in rt: on a chain from the constant key) gives 0 or the value of another listed call -/
def KeyHit (I : Inst) (E : List (LedgerRules.Safe.Call W4)) : Prop := ∃ a ∈ E, a.1 = 1044 ∧ (I.x.o.H a.1 a.2 = zero I.o ∨ ∃ e ∈ E, a ≠ e ∧ I.x.o.H a.1 a.2 = I.x.o.H e.1 e.2)
theorem nc_x {I : Inst} {E} (n : NC I.o.H (zero I.o) E) (k : ¬ KeyHit I E) : NC I.x.o.H (zero I.o) E := by
  refine ⟨fun a u e v q => Classical.byContradiction fun d => ?_, fun a u q => ?_⟩ <;> by_cases i : a.1 = 1044
  · exact k ⟨a, u, i, .inr ⟨e, v, d, q⟩⟩
  · by_cases j : e.1 = 1044; exact k ⟨e, v, j, .inr ⟨a, u, Ne.symm d, q.symm⟩⟩
    rw [x_other _ i, x_other _ j] at q; exact d (n.1 a u e v q)
  · exact k ⟨a, u, i, .inl q⟩
  · exact n.2 a u (x_other _ i _ ▸ q)
theorem ownU_t2 (o P k cut z) : T2 (ownU o P k cut z) := by
  simp only [ownU, T2, cons_append, forall_mem_cons, forall_mem_append, forall_mem_flatMap, forall_mem_map, Bu.v]
  exact ⟨by decide, ⟨⟨T2.of (by simp [trE, LedgerRules.RecursiveRows.parts, LedgerRules.RecursiveRows.full]), fun _ _ => T2.of tree_tc⟩, fun _ _ => ⟨by decide, by decide, fun _ _ => by decide⟩⟩, fun f m => by
    obtain ⟨_, -, m⟩ := mem_flatMap.1 m; cases f; exacts [.inl (by decide : DomainTagNumber.DV < 64), .inl (by decide : DomainTagNumber.DS < 64), (fact_vs m _ _ rfl).elim]⟩
theorem lay_pin (k j) : ((pinU k).at (phiU k j).1).lay = true := by
  have y : ∀ G ∈ [10, 4], ({ BlakeRowVerifier.pin with G } : BlakeRowVerifier.Par).lay = true := by decide +kernel
  unfold phiU; split; exacts [y 10 (.head _), y 4 (.tail _ (.head _))]
theorem rowU_ok {c z ct g} (o : rowU c z ct g = true) : recWide c z ct (decW g.key) = true ∧ [g.n, g.rk + 2, g.top] = [hn 65, rk 65, 65] ∧ g.ka = kA ∧ okD (pinU cidH) c.nt c.chid 332 = true := by
  simpa only [rowU, Bool.and_eq_true, decide_eq_true_eq] using o
theorem inst_eq {cs : ℕ → CompiledCircuits.Cfg} (h : ∀ t, (cs 0).next (cs t) = true) (t) : (cs t).instQ (next_el h t).2.1 (cs t).chid QuadByteHash.p12 = I0 h ∧ cE (cs t) = cE (cs 0) := by
  have e := next_el h t; have v : (cs t).cv = (cs 0).cv := by funext j; simp only [cv, e.2.1, (next_el h 0).2.1, e.2.2.2.2.2.1, e.2.2.2.2.2.2.1]
  exact ⟨by simp only [instQ, Inst.mk.injEq, v, e.2.2.2.2.2.1, e.2.2.2.2.2.2.1, and_self], by unfold cE; rw [e.2.2.2.2.2.1, e.2.2.2.2.2.2.1]⟩
/-- AllK (the child) is rare to fail on ideal logs, and so is GoodX (step_F, whose premises are the second part). On logs G, D0, DR where both hold, tables tb and row witnesses y are decoded. If THE node on THE lane accepts raw blocks and each stamp
    has committed tables TreeR at the node's digest (a hypothesis of extraction; G and D0 then hold calls of the real hash, which is the random-oracle heuristic) with Svc for each hv (a hypothesis on service proofs, whose calls are Ds), then Fresh, LaneSafe and EndHU on the records in the row files, or a break.
    Steps, records and calls are functions of the tables and logs. -/
def EndUReg {cs : ℕ → CompiledCircuits.Cfg} (h : ∀ t, (cs 0).next (cs t) = true) (Z : ℕ → Fs) (ct : ℕ → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct) (g : ℕ → Rgy) : Prop :=
    let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12
    (∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllK c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧ (okD (pinU cidH) c.nt c.chid 332 = true ∧ ∀ j < 15, ((pinU cidH).at (phiU cidH j).1).lay = true) ∧
    ∀ G : Lg, AllK c.chid G → ∃ tb : ℕ → ℕ → Asg → ℕ → ℕ → UInt64, ∀ (ι : Type) (ks : ι → Leaf.Dg × Leaf.Dg) U Lk (D0 DR : Finset TowerProofs.SqueezeOracle.Ent), GoodX ks U Lk (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 D0 DR → ∃ y : W4 × W4 → ℕ → TowerField.K,
    ∀ ln v0 sub must, let n := cfBr (primL ln v0) sub must fun t => (cs (t - 1)).branch
    ∀ L cut Vf xs ch s, AcceptedU I.o c.P (H0 cs) (schC cs) L (laneNet (primL ln v0) I.o n) (fun _ => cidH) cut g Vf xs ch s → ∀ (Ds : Cs W4) (X : ℕ × Pack W4 × LedgerRules.Bytes → List (ℕ × Asg)),
    let Q := stamps F.at' (xs.map (·.2.2)) ch; let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs
    let W := fun q : ℕ × Pack W4 × LedgerRules.Bytes => rdL (Z q.1) (ct q.1) (X q); let ob := fun q => PaymentCircuits.pool (cs q.1) (Z q.1) I (W q); let sp := fun q => (ob q).flatMap (·.2.2); let rc := Q.flatMap fun q => rcs (Z q.1) (W q)
    let ev := fun q : ℕ × Pack W4 × LedgerRules.Bytes => (cut q.2.1.length q.2.2).2; let ws := fun q : ℕ × Pack W4 × LedgerRules.Bytes => [[(trE I.o (wsU I.o cidH (stmU I.o (F.at' q.1) cut q.2))).1]]
    let D := ((range (3 + 5)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length)) ++
      (Q.flatMap (fun q => ownU I.o (F.at' q.1) cidH cut q.2 ++ (sp q).flatMap (·.calls I.o c.d 1)) ++
        (Q.flatMap (fun q => cal (cs q.1) (Z q.1) I (tb q.1) (W q)) ++ (rc.flatMap (fun x => let z := rdX 332 (y x); [tkC z.1, (202, [z.2, LedgerRules.RecursiveRows.hc I.o (tkC z.1)])]) ++ Ds))); let E := CachedHistory.rt I.x.o (cE c 9) D; let Row := RowU fun l u z => (l, u) ∈ rc ∧ z = rdX 332 (y (l, u))
    (∀ a ∈ Ds, domD a) → (∀ q ∈ Q, TreeR (cs q.1) (Z q.1) (X q) G D0 (digest I.o (g q.1) true (anc I.o q.2.1) (ws q) (ev q)) ∧ ∀ w, (3, w) ∈ W q → Svc (cs q.1) (Z q.1).e I E w) →
    (∀ q ∈ Q, PaymentCircuits.Dec (cs q.1) (Z q.1) (tb q.1) (W q) G) ∧ (∀ x ∈ rc, RecU (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 D0 DR x.1 x.2 (y x)) ∧ (∀ f a Y, Row f a → Shut ks U Lk a Y → Y f) ∧
    ∀ Sh Bx, Sm Bx → let lz := (xs.map (·.2.1)).map fun x => (cutG x).1; let BL := laneB I.o n Sh Bx (lblks I.o c.P lz ch)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) ((Fresh ch ∧ LaneSafe I.o c.P n (n.lim BL) Sh lz ch s.2.1) ∧ BrkD c.nt c.chid c.chid QuadByteHash.p12 D
      ((KeyHit I E ∨ ∃ q ∈ Q, LostC (cs q.1) (Z q.1) (W q)) ∨ (∃ q ∈ Q, LostP c.nt c.chid ((g q.1).n, hdr I.o (g q.1) true (anc I.o q.2.1) (ws q) (ev q)) (ob q)) ∨ ∀ B, Tg B → ∃ R0, ∀ R ≥ R0,
        EndHU (Shut ks U Lk) c.nt c.chid c.chid QuadByteHash.p12 c.P c.d (cs · |>.dial) Row ch s.1 B D vs Q (fun q => (sp q).flatMap (·.base)) R ⟨(dials h).base, (dials h).each⟩))
set_option maxHeartbeats 800000 in
open Classical in
attribute [local irreducible] rowU pinU phiU BlakeRowVerifier.Par.lay LostP LostC GoodFrame TwoLoose kA LedgerRules.RecursiveRows.RecursiveSoundness.Tied recOk blkW kept TreeR rdL PaymentCircuits.Tree PaymentCircuits.Dec cal Svc recs Links PaymentCircuits.pool AllK digest hdr FrameRows.trap RecU TowerProofs.SqueezeOracle.Good cidH oneOk okD EndU EndX Shut
  TowerProofs.SlotPrograms.Prog.checkB ownU TowerProofs.SlotPrograms.lane Rows LogsR CachedHistory.rt cE KeyHit OrBreak in
theorem recU_end {cs : ℕ → CompiledCircuits.Cfg} (h : ∀ t, (cs 0).next (cs t) = true) {Z : ℕ → Fs} {ct : ℕ → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct} {g : ℕ → Rgy} (o : ∀ t, rowU (cs t) (Z t) (ct t) (g t) = true) (rm : ∀ t u, (cs u).dial.p.room ≤ wideQuad (cs 0).P false (cs t).dQuad) : EndUReg h Z ct g := by
  unfold EndUReg; intro I c F
  have r := fun t => (Bool.and_eq_true_iff.1 (rowU_ok (o t)).1).1; have r' := fun t => (rowU_ok (o t)).2
  have d : ∀ t, (cs t).d = c.d := fun t => by have := h t; simp only [Cfg.next, Bool.and_eq_true, decide_eq_true_eq, cons.injEq] at this; exact this.2.2.2.2.2.2.2.2.1
  have n := fun t => (next_el h t).2.2; have p : ∀ t, (cs t).P = F.at' t := fun t => (n t).1.symm
  refine ⟨(PaymentCircuits.dial (r 0)).2, ⟨(r' 0).2.2, fun _ _ => lay_pin ..⟩, fun G ak => ?_⟩
  choose tb gd using fun t => goodU (r t) (next_el h t).2.1 (G := G) (by rw [show (cs t).chid = _ from (n t).2.2.2.2.1]; exact ak)
  refine ⟨tb, fun ι ks U Lk D0 DR go => ?_⟩
  obtain ⟨f, gr⟩ := go.1
  choose! y hy using fun (x : W4 × W4) (u : rrU (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 D0 DR x.1 x.2 = true) => of_decide_eq_true u
  refine ⟨y, fun ln v0 sub must L cut Vf xs ch s ac Ds X => ?_⟩
  intro Q vs as W ob sp rc ev ws D E Row wd e
  have ac' := AcceptedU.split (F := F) ac; have nd := ac'.1.toNode; have tr := fun q u => ((e q u).1.tree (rowU_ok (o _)).1).2; replace gd := fun q u => gd _ _ _ _ (tr q u)
  have ry : ∀ x ∈ rc, RecU (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 D0 DR x.1 x.2 (y x) := forall_mem_flatMap.2 fun q u => forall_mem_flatMap.2 fun x m => forall_mem_map.2 fun z v => hy _ (by
    have t := tr q u; unfold PaymentCircuits.Tree at t; obtain ⟨m, i⟩ := mem_filter.1 m; replace i := of_decide_eq_true i; have t := t.1 x m
    rw [← (n q.1).2.2.2.1, ← (n q.1).2.2.2.2.1]; exact rows_rr (I := (cs q.1).instQ (next_el h q.1).2.1 (cs q.1).chid QuadByteHash.p12) rfl gr i ((parts (r q.1)).2.2 _ t.1.1) t.1.2 (t.2.2 i) z v)
  have un : ∀ f a Y, Row f a → Shut ks U Lk a Y → Y f := fun _ _ _ ⟨u, al, m, z⟩ => shut go _ _ _ ⟨u, al, _, ry _ m, z⟩
  have t2 : ∀ {l : Cs W4}, T2 l → ∀ c ∈ l, domD c := fun u c m => .inl (by have := u c m; omega)
  refine ⟨fun q u => (gd q u).1.1, ry, un, fun Sh Bx sx => (span_lane h br_ok (net_run _ _ _ ac'.2.1) Sh Bx sx).imp fun v => ⟨v, brkD (dom_all (k := dials h) nd (Q := ([] : List Empty)) (e := nofun) (Pt := nofun) (p := nofun) (st := nofun)
    (forall_mem_append.2 ⟨forall_mem_flatMap.2 fun _ _ => t2 (forall_mem_append.2 ⟨ownU_t2 _ _ _ _ _, forall_mem_flatMap.2 fun s _ => st_t2 s⟩), forall_mem_append.2 ⟨forall_mem_flatMap.2 fun q u a v => ?_,
      forall_mem_append.2 ⟨forall_mem_flatMap.2 fun _ _ => t2 (by simp [T2, tkC]), wd⟩⟩⟩)) fun nc => Classical.or_iff_not_imp_left.2 fun bad => Classical.or_iff_not_imp_left.2 fun nl B tg => ?_⟩⟩
  · have := (gd q u).1.2.1; rw [(inst_eq h _).1] at this; exact (this a v).elim (fun _ => .inl (by omega)) fun w => (w a (.head _)).imp_left (by omega)
  have s1 : ∀ t, ancsC I.o (F.at' t) as ⊆ D ∧ filesCQuad I.o false (setOf (F.at' t) false vs) ((F.at' t).x vs.length) ⊆ D := fun _ => append_subset.1 fun _ u => mem_append_left _ (mem_append_right _ u)
  have s0 : ∀ j < 3 + 5, ca (emp I.o j) (emp I.o j) ∈ D := fun j u => mem_append_left _ (mem_append_left _ (mem_map_of_mem (mem_range.2 u)))
  have cm := fun t => p t ▸ (parts (r t)).1.2.2.1; have wd := fun t => fitD (k := dials h) nd (rm t)
  refine ((node_U0 (sg := fun _ _ => false) (lk := fun _ _ => true) (cv := I.cv) (re := I.real) (rr := fun _ l u => (l, u) ∈ rc) (dials h) tg (parts (r 0)).1.2.1 ob _ (fun t => (r' t).2.1) (fun q => ?_) ac (fun t => by rw [(cons.inj (r' t).1).1]; exact S.ok.1.2) nc s0
    (fun t => ⟨(s1 t).1, (s1 t).2, wd t, cm t⟩) (fun _ l u m => ?_) fun q u _ => ?_).2.resolve_left nl).imp fun _ e R l => (e R l).imp_right (.imp fun _ => .imp_right fun e n a x v => (e n a x v).theft un)
  · rw [← (n q.1).2.2.2.1, ← (n q.1).2.2.2.2.1]; unfold ob PaymentCircuits.pool; exact tied
  · replace m := of_decide_eq_true m; have v := RecU.good go.2 (ry _ m); have b3 := (LedgerRules.Safe.readsQuad c.nt c.chid c.chid QuadByteHash.p12).b3
    have k : ∀ a ∈ (let z := rdX 332 (y (l, u)); [tkC z.1, (202, [z.2, LedgerRules.RecursiveRows.hc I.o (tkC z.1)])]), a ∈ D := fun a i => mem_append_right _ (mem_append_right _ (mem_append_right _ (mem_append_left Ds (mem_flatMap.2 ⟨_, m, i⟩))))
    exact ⟨_, ⟨m, rfl⟩, k _ (.head _), k _ (.tail _ (.head _)), by rw [show LedgerRules.RecursiveRows.hc _ (tkC _) = _ from b3 201 _ (by decide)]; exact v.1.trans (b3 202 _ (by decide)).symm⟩
  have j := (gd q u).2; rw [(inst_eq h _).1, (inst_eq h _).2, p, d] at j
  clear gd
  obtain ⟨j1, j2, j3, j4, j5⟩ := (j D vs as (fun _ _ => false) (fun l u => (l, u) ∈ rc) nc (nc_x (nc.mono rt_sub) fun v => bad (.inl v)) (fun _ v => mem_append_right _ (mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨q, u, v⟩))))
    ⟨F.ok _, (node_ctx (k := dials h) nd q.1).1, (s1 _).1, (s1 _).2, s0, wd _, cm _, (dials h).base.2⟩ (e q u).2
    fun x a i z v => decide_eq_true (mem_flatMap.2 ⟨q, u, mem_flatMap.2 ⟨x, mem_filter.2 ⟨a, decide_eq_true i⟩, mem_map_of_mem v⟩⟩)).resolve_left fun v => bad (.inr ⟨q, u, v⟩)
  exact ⟨(r' q.1).2.1 ▸ j1, j2, j3, j4, j5, fun _ v => mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨q, u, v⟩))⟩
#print axioms recU_end
end CompiledCircuits.PaymentCircuits
