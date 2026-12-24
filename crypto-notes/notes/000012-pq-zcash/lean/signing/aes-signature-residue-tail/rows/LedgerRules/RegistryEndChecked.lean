import LedgerRules.RegistryWideBlocks
import LedgerRules.RegistryClosedLinked
import LedgerRules.SpanMixedTables
/-! THE END with the recursive design's files checked: from raw blocks and linked ROWS to the device, on any table of recursive-design rows and checked tower or seal rows. -/
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace CompiledCircuits.Cfg
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.DerivationTables
variable {σ τ ρ : Type} (b : Ln3 σ τ ρ) (l : List (Ln3 σ τ ρ)) (g : TowerProofs.Rows.D → Option Crt) (sh : TowerProofs.Rows.D → Rgy) (ex : TowerProofs.Rows.D → Ex) (m : PS W4) (cap cbLn : ℕ) (L : Lim) (S : TowerProofs.Rows.D → Shp) (z : TowerProofs.Rows.D → Fs) (ct : TowerProofs.Rows.D → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct)
/-- THE TEST: mixX, and the files z of each recursive-design row under its dials and numbers S -/
def mixK : Bool := mixX b l g sh ex m cap cbLn L && (b :: l).all fun x => let p := x.2.1.pin; let _ := S p
  !isC ex x || (recWide x.2.1.c (z p) (ct p) (decW ⟨p.a, p.b, p.c, p.d⟩) && [(sh p).n, (sh p).rk + 2, (sh p).top] = [hn 65, rk 65, 65])
/-- a keyed step of the service chain (in rt: on a chain from the constant key) gives 0 or the value of another listed call -/
def KeyHit (I : Inst) (E : List (LedgerRules.Safe.Call W4)) : Prop := ∃ a ∈ E, a.1 = 1044 ∧ (I.x.o.H a.1 a.2 = zero I.o ∨ ∃ e ∈ E, a ≠ e ∧ I.x.o.H a.1 a.2 = I.x.o.H e.1 e.2)
variable {b l g sh ex m cap cbLn L S z ct}
theorem nc_x {I : Inst} {E} (n : NC I.o.H (zero I.o) E) (k : ¬ KeyHit I E) : NC I.x.o.H (zero I.o) E := by
  refine ⟨fun a u e v q => Classical.byContradiction fun d => ?_, fun a u q => ?_⟩ <;> by_cases i : a.1 = 1044
  · exact k ⟨a, u, i, .inr ⟨e, v, d, q⟩⟩
  · by_cases j : e.1 = 1044; exact k ⟨e, v, j, .inr ⟨a, u, Ne.symm d, q.symm⟩⟩
    rw [x_other _ i, x_other _ j] at q; exact d (n.1 a u e v q)
  · exact k ⟨a, u, i, .inl q⟩
  · exact n.2 a u (x_other _ i _ ▸ q)
theorem inst_eq {cs : ℕ → Cfg} (h : ∀ t, (cs 0).next (cs t) = true) (t) : (cs t).instQ (next_el h t).2.1 (cs t).chid QuadByteHash.p12 = I0 h ∧ cE (cs t) = cE (cs 0) := by
  have e := next_el h t; have v : (cs t).cv = (cs 0).cv := by funext j; simp only [cv, e.2.1, (next_el h 0).2.1, e.2.2.2.2.2.1, e.2.2.2.2.2.2.1]
  exact ⟨by simp only [instQ, Inst.mk.injEq, v, e.2.2.2.2.2.1, e.2.2.2.2.2.2.1, and_self], by unfold cE; rw [e.2.2.2.2.2.1, e.2.2.2.2.2.2.1]⟩
set_option maxHeartbeats 800000 in
open Classical in
attribute [local irreducible] DevX NestKS GivesKS UnitsS tabX LostP LostC FrameRows.GoodFrame Files TwoLoose OrBreak sealOk ckK okKS kA LedgerRules.RecursiveRows.RecursiveSoundness.Tied recOk blkW DerivationTables.kept DerivationTables.Tree Dec cal Svc Ver sgs VerO Links DerivationTables.pool AllK digest hdr FrameRows.trap rt cE KeyHit in
/-- END. AllK, the history child's good event, is rare to fail on ideal logs. On a log G where it holds, tables tb are decoded. If THE node accepts, and each recursive-design stamp has a Tree of assignments at the node's digest
    (a hypothesis on the proof system; TreeR.tree gives it from the committed tables; G is then a log of real hash calls, which is the random-oracle heuristic) with Svc for each hv (a hypothesis on the sync service's proofs, whose calls are Ds), then span_mixX's end on the signatures in the row files, or a break.
    Steps, signatures and calls are functions of the assignments and tables. -/
theorem rec_mix (o : mixK b l g sh ex m cap cbLn L S z ct = true) : ∃ k : tabX b l ex = true, let h := tab_ex k; let cs := cfg b l; let W := rw b l; let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12; let A := tableOf b l ex m cap
    let kc := fun r => isC ex ((b :: l).getD r b); let cy := fun t => kc (idx l t); let gy := fun t => rgy sh (W (idx l t)).pin; let Z := fun t => z (W (idx l t)).pin; let N := fun t => S (W (idx l t)).pin
    (∀ R, TiedBase (famX cy h R) A c.d 1) ∧ (∀ t, cy t = true → recWide (S := N t) (cs t) (Z t) (ct (W (idx l t)).pin) (decW (gy t).key) = true ∧
      ∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllK c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧ ∃ (n : ∀ r, (W r).c.ts = 1) (Dn : ℕ → _), (∀ r, kc r = false → TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB (W r).m = (W r).pin ∧ GivesKS ((b :: l).getD r b) (n r) (Dn r) (g (W r).pin)) ∧
    ∀ G, AllK c.chid G → ∃ tb : ℕ → _, ∀ ptr pa (st : LedgerRules.Bytes → LedgerRules.Bytes) (Ck : ℕ → Ask → Bool) (Vf : ℕ → _), (∀ t q, let r := W (idx l t); cy t = false → Ck t q = true → ckK ptr pa st r.cap r.m (g r.pin).isSome q = true) →
    ∀ ln v0 sub must, let q := laneC b l ln v0 sub must
    ∀ ls ch s Ak Q0, AccX I c.P (H0 cs) (schC cs) (brAt b l ex) (fun _ => L) (laneNet (primL ln v0) I.o q) Ck (fun t y => !cy t || sealOk I.o (cs t).P (gy t) (Vf t) st y.1 y.2) ls ch s Ak Q0 →
    ∀ Ds (X : ℕ × Pack W4 × LedgerRules.Bytes → List (ℕ × Asg)),
    let Q := Q0.filter (cy ·.1); let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs
    let ob := fun y => DerivationTables.pool (S := N y.1) (cs y.1) (Z y.1) I (X y); let sp := fun y => (ob y).flatMap (·.2.2); let sg := fun t a u => decide (∃ y ∈ Q, y.1 = t ∧ ∃ x ∈ X y, ∃ v ∈ sgs (S := N t) (cs t) (Z t).d x.1 x.2, VerO (S := N t) v (a, u))
    let D := ((range (3 + 5)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length)) ++
      (Q.flatMap (fun y => (evH I.o (F.at' y.1) y.2.1 (sp y) []).own I.o (F.at' y.1) 4094 y.2.1 ++ (sp y).flatMap (·.calls I.o c.d 1)) ++ (Q.flatMap (fun y => cal (S := N y.1) (cs y.1) (Z y.1) I (tb y.1) (X y)) ++ Ds))
    let E := rt I.x.o (cE c 9) D
    (∀ a ∈ Ds, domD a) → (∀ y ∈ Q, DerivationTables.Tree (S := N y.1) (cs y.1) (Z y.1) (X y) G (digest I.o (gy y.1) true (anc I.o y.2.1) (opens I.o (F.at' y.1) y.2.1) (st y.2.2).tail) ∧ ∀ w, (3, w) ∈ X y → Svc (cs y.1) (Z y.1).e I E w) →
    (∀ y ∈ Q, Dec (cs y.1) (Z y.1) (tb y.1) (X y) G) ∧ ∀ Sh Bx, Sm Bx → let lz := ls.map fun x => (cutG x).1; let BL := laneB I.o q Sh Bx (lblks I.o c.P lz ch); let As := fun r => (Ak.filter (idx l ·.1 = r)).map (·.2)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o c.P q (q.lim BL) Sh lz ch s.2.1 ∧ BrkD c.nt c.chid c.chid QuadByteHash.p12 (if Q = [] then [] else D)
      ((∃ y ∈ Q, KeyHit I E ∨ LostC (S := N y.1) (cs y.1) (Z y.1) (X y)) ∨ (∃ y ∈ Q, LostP c.nt c.chid ((gy y.1).n, hdr I.o (gy y.1) true (anc I.o y.2.1) (opens I.o (F.at' y.1) y.2.1) (st y.2.2).tail) (ob y)) ∨
      NestKS (fun r => Dn r ptr pa st (As r)) (fun r => (W r).c.UnitsS (n r) (As r)) (fun Y => ∃ R0, ∀ R ≥ R0, DevX cy h A sg ch D Q (fun y => (sp y).flatMap (·.base)) (Y ∘ idx l) R)
        ((range (l.length + 1)).filter (!kc ·)) fun _ => [])) := by
  obtain ⟨o, r⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨k, ti, n, Dn, gv, H⟩ := span_mixX o; have r' := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).1).2
  refine ⟨k, ?_⟩; intro h cs W I c F A kc cy gy Z N
  replace r' := fun t => Bool.and_eq_true_iff.1 (all_eq_true.1 r' _ (row_mem b l (idx l t)))
  replace r : ∀ t, cy t = true → recWide (S := N t) (cs t) (Z t) (ct (W (idx l t)).pin) (decW (gy t).key) = true := fun t i => (Bool.and_eq_true_iff.1 ((Bool.or_eq_true_iff.1 (all_eq_true.1 r _ (row_mem b l (idx l t)))).resolve_left (by rw [show isC ex _ = true from i]; nofun))).1
  have d : ∀ t, (cs t).d = c.d := fun t => (ti 0 _ (brAt_mem t)).2.1
  have el := fun t => (next_el h t).2.2; have p : ∀ t, (cs t).P = F.at' t := fun t => (el t).1.symm; have pl : ∀ t, (cs t).chid = c.chid := fun t => (el t).2.2.2.2.1
  refine ⟨ti, fun t i => ⟨r t i, pl t ▸ (DerivationTables.dial (S := N t) (Bool.and_eq_true_iff.1 (r t i)).1).2⟩, n, Dn, gv, fun G ak => ?_⟩
  choose! tb gd using fun t i => goodH (S := N t) (Bool.and_eq_true_iff.1 (r t i)).1 (next_el h t).2.1 (G := G) (by rw [pl]; exact ak)
  refine ⟨tb, fun ptr pa st Ck Vf ck ln v0 sub must ls ch s Ak Q0 ac Ds X => ?_⟩
  intro Q vs as ob sp sg D E wd e; replace gd := fun y (u : y ∈ Q) => gd _ (mem_filter.1 u).2 _ _ (e y u).1
  refine ⟨fun y u => (gd y u).1.1, fun Sh Bx sx => ?_⟩
  replace wd : ∀ a ∈ Q.flatMap (fun y => cal (S := N y.1) (cs y.1) (Z y.1) I (tb y.1) (X y)) ++ Ds, domD a := forall_mem_append.2 ⟨forall_mem_flatMap.2 fun y u a v => by
    have := (gd y u).1.2.1; rw [(inst_eq h _).1] at this; exact (this a v).elim (fun _ => .inl (by omega)) fun w => (w a (.head _)).imp_left (by omega), wd⟩
  obtain ⟨u, -⟩ := AccX.split (I := I) (F := F) (fun t => ⟨(el t).1.symm, (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.1 (r' t).1).2⟩) ac
  have y := AccS.node (I := I) (F := F) u
  refine (H ptr pa st Ck Vf ck ln v0 sub must ls ch s Ak Q0 ac sg (fun _ _ => false) (fun _ _ => false) 5 _ ob (fun _ => []) wd Sh Bx sx).imp
    (·.imp_right (OrBreak.imp · fun ⟨nc, H⟩ => Classical.or_iff_not_imp_left.2 fun bad => H fun x u => ⟨?_, ?_⟩))
  · rw [← (el x.1).2.2.2.1, ← (el x.1).2.2.2.2.1]; unfold ob DerivationTables.pool; exact tied (S := N x.1)
  have j := (gd x u).2; rw [(inst_eq h _).1, (inst_eq h _).2, p, d] at j; replace nc := nc (ne_nil_of_mem u)
  have r0 := of_decide_eq_true ((Bool.or_eq_true_iff.1 (r' x.1).2).resolve_left (by rw [show isC ex _ = true from (mem_filter.1 u).2]; nofun))
  have cx : Ctx I.o (F.at' x.1) (cs x.1).dQuad (cs x.1).m 5 D vs as := ⟨F.ok _, (node_ctx (k := dials h) y.2.1.toO x.1).1, fun _ u => mem_append_left _ (mem_append_right _ (mem_append_left _ u)), fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ u)),
    fun j u => mem_append_left _ (mem_append_left _ (mem_map_of_mem (mem_range.2 u))), fitD (k := dials h) y.2.1.toO fun u => by rw [cfgX k]; exact r0.2.2.2 _ (row_mem b l _), r0.1.2.1, (dials h).base.2⟩
  clear H gd
  exact (j D vs as (sg x.1) _ _ nc (nc_x (nc.mono rt_sub) fun v => bad ⟨x, u, .inl v⟩) (fun _ v => mem_append_right _ (mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨x, u, v⟩)))) cx (e x u).2
    fun y a v i _ w => decide_eq_true ⟨x, u, rfl, y, a, v, i, w⟩).resolve_left fun v => bad ⟨x, u, .inr v⟩
#print axioms rec_mix
end CompiledCircuits.Cfg
