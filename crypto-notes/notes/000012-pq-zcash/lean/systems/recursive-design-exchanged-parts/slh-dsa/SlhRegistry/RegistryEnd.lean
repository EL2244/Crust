import SlhRegistry.RegistriesUnion
/-! THE END on any table of rows of the row-file registry and of the SLH-DSA registry (stock SLH-DSA): from raw blocks and committed tables to the devices and to strings that pass SlhRows.verify. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt CompiledCircuits.SlhRegistry.shpSlh
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows
variable {σ τ ρ : Type} (b : Ln3 σ τ ρ) (l : List (Ln3 σ τ ρ)) (sh : TowerProofs.Rows.D → Rgy) (ex : TowerProofs.Rows.D → Ex) (m : PS W4) (cap cbLn : ℕ) (L : Lim) (z : TowerProofs.Rows.D → Rg) (ct : TowerProofs.Rows.D → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct)
variable {b l sh ex m cap cbLn L z ct}
set_option maxHeartbeats 800000 in
attribute [local irreducible] DevL RowPred.EndL rowsOk tabOk LostP TwoLoose OrBreak BrkD kA AllK digest FrameRows.trap rt DerivationTables.cE KeyHit Rg.ok Rg.rd Rg.pool Rg.cal Rg.Dec Rg.LostC Rg.Owes Rg.Fills RecursiveSoundness.valid in
/-- END. AllK, the history child's good event, is rare to fail on ideal logs. On a log G where it holds, tables tb are decoded. If THE node (checkRow, THE lane, sealOk under the registry of the height) accepts and each stamp has Owes at the node's digest,
    then LaneSafe and DevL with places filled as the row of the spending block says, or a break on explicit lists. -/
theorem rec_slh (o : mixUnion b l sh ex m cap cbLn L z ct = true) : ∃ k : tabOk b l = true, let h := tab_el k; let cs := cfg b l; let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12; let A := tableOf b l ex m cap
    let p := fun t => (rw b l (idx l t)).pin; let g := fun t => rgy sh (p t)
    (∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllK c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧
    ∀ G, AllK c.chid G → ∃ tb : ℕ → _, ∀ (st : LedgerRules.Bytes → LedgerRules.Bytes) Ck (Vf : ℕ → _) ln v0 sub must, let q := laneC b l ln v0 sub must
    ∀ ls ch s Ak Q, AccX I c.P (H0 cs) (schC cs) (brAt b l ex) (fun _ => L) (laneNet (primL ln v0) I.o q) Ck (fun t y => sealOk I.o (cs t).P (g t) (Vf t) st y.1 y.2) ls ch s Ak Q →
    ∀ Ds (W : ℕ × Pack W4 × LedgerRules.Bytes → List (ℕ × Asg)),
    let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs
    let ob := fun y => (z (p y.1)).pool (cs y.1) I (W y); let sp := fun y => (ob y).flatMap (·.2.2)
    let D := ((range (3 + 5)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length)) ++
      (Q.flatMap (fun y => (evH I.o (F.at' y.1) y.2.1 (sp y) []).own I.o (F.at' y.1) 4094 y.2.1 ++ (sp y).flatMap (·.calls I.o c.d 1)) ++
        (Q.flatMap (fun y => (z (p y.1)).cal (cs y.1) I (tb y.1) (W y)) ++ Ds))
    let E := rt I.x.o (DerivationTables.cE c 9) D
    (∀ a ∈ Ds, domD a) → (∀ y ∈ Q, (z (p y.1)).Owes (cs y.1) I (W y) G E (digest I.o (g y.1) true (anc I.o y.2.1) (opens I.o (F.at' y.1) y.2.1) (st y.2.2).tail)) →
    (∀ y ∈ Q, (z (p y.1)).Dec (cs y.1) (tb y.1) (W y) G) ∧ ∀ Sh Bx, Sm Bx → let lz := ls.map fun x => (cutG x).1; let BL := laneB I.o q Sh Bx (lblks I.o c.P lz ch)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o c.P q (q.lim BL) Sh lz ch s.2.1 ∧ BrkD c.nt c.chid c.chid QuadByteHash.p12 D
      ((KeyHit I E ∨ ∃ y ∈ Q, (z (p y.1)).LostC (cs y.1) (W y) ∨ LostP c.nt c.chid ((g y.1).n, hdr I.o (g y.1) true (anc I.o y.2.1) (opens I.o (F.at' y.1) y.2.1) (st y.2.2).tail) (ob y)) ∨
      ∃ R0, ∀ R ≥ R0, DevL h A (fun t ws u => ∃ y ∈ Q, y.1 = t ∧ (z (p t)).Fills (cs t) I (W y) ws u) ch D Q (fun y => (sp y).flatMap (·.base)) R)) := by
  obtain ⟨o, r'⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨o, r⟩ := Bool.and_eq_true_iff.1 o; replace o := (Bool.and_eq_true_iff.1 o).1; have k := (rows_tab o).1
  refine ⟨k, ?_⟩; intro h cs I c F A p g
  have r := fun t => of_decide_eq_true (all_eq_true.1 r _ (row_mem b l (idx l t)))
  have d : ∀ t, (cs t).d = c.d := fun t => (own_row k o t _ (brAt_mem t) rfl).2
  have gv := fun t => have el := (next_el h t).2.2; Rg.gives (c := cs t) (I := I) (P := F.at' t) (nt := c.nt) (chw := c.chid) (z (p t)) (all_eq_true.1 r' _ (row_mem b l (idx l t))) (next_el h t).2.1 ⟨(inst_eq h t).1, el.1.symm, d t, el.2.2.2.1, el.2.2.2.2.1, (inst_eq h t).2⟩
  refine ⟨(gv 0).1, fun G ak => ?_⟩
  choose tb gd using fun t => (gv t).2 G ak
  refine ⟨tb, fun st Ck Vf ln v0 sub must ls ch s Ak Q ac Ds W => ?_⟩
  intro vs as ob sp D E wd e
  replace gd := fun y (u : y ∈ Q) => gd y.1 (W y) D (g y.1).n _ (digest_eq (g := g y.1) ▸ e y u :)
  refine ⟨fun y u => (gd y u).1.1, fun Sh Bx sx => ?_⟩
  obtain ⟨u0, q1, q2⟩ := AccX.split (I := I) (F := F) (br_rows k fun t => (r t).2.2.2.1) ac
  have y0 := AccS.node (I := I) (F := F) u0; have nd := y0.2.1.toO
  refine (span_lane h br_ok (net_run _ _ _ y0.2.2) Sh Bx sx).imp fun v => ⟨v.2, brkD (dom_all (k := dials h) nd (forall_mem_append.2 ⟨forall_mem_flatMap.2 fun y u => (gd y u).1.2,
    wd⟩)) fun nc => Classical.or_iff_not_imp_left.2 fun bad => ?_⟩
  have a : c.d < 64 := Nat.lt_two_pow_self.trans_le (((r 0).1.trans (next_el h 0).2.2.2.2.2.2.2.1.le).trans (by decide))
  refine (RowPred.row_pred_end (v0 := fun t => (cs t).dial) (dp := 5) (as := as) _ (fun l r i => (q2 l r i).2) v.1 nc fun y u => ?_).imp fun _ j R i => devL (j R i _ (node_R (k := dials h) nd R :)) v.1 (rows_tab o).2 (tied_rows k o)
  obtain ⟨sl, l', r', i1, -, i2⟩ := q1 y u
  have cx : Ctx I.o (F.at' y.1) (cs y.1).dQuad (cs y.1).m 5 D vs as := ⟨F.ok _, (node_ctx (k := dials h) nd y.1).1, fun _ u => mem_append_left _ (mem_append_right _ (mem_append_left _ u)), fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ u)),
    fun j u => mem_append_left _ (mem_append_left _ (mem_map_of_mem (mem_range.2 u))), fitD (k := dials h) nd fun u => by rw [cfg0 k]; exact (r y.1).2.2.2.2.2.2 _ (row_mem b l _), (r y.1).2.1, (dials h).base.2⟩
  have e6 : _ ⊆ D := fun _ v => mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨y, u, v⟩))
  have j := (gd y u).2
  obtain ⟨⟨⟨sg, j1⟩, j2, j3⟩, j4⟩ := j vs as nc (fun v => bad (.inl v)) (fun _ v => mem_append_right _ (mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨y, u, v⟩)))) cx
    a (r y.1).2.2.1 (fun v => bad (.inr ⟨y, u, .inl v⟩)) fun v => bad (.inr ⟨y, u, .inr v⟩)
  replace sl := (Bool.and_eq_true_iff.1 sl).2; simp only [nodeR, Bool.and_eq_true, all_eq_true, beq_iff_eq] at sl
  exact ⟨cx, fun x i => (node_ctx (k := dials h) nd y.1).2 l' r' i1 x (mem_flatten.2 ⟨_, i2, i⟩), j4, fun s i _ v => let ⟨w, i, j⟩ := mem_flatMap.1 i; e6 (mem_append_right _ (mem_flatMap.2 ⟨w, i, mem_append_right _ (mem_flatMap.2 ⟨_, j, v⟩)⟩)),
    RowPred.held_ev cx.1 (opsQuad_num _ _ _ _) a ⟨d y.1 ▸ (r y.1).1, ((dials h).each _).2⟩ nc j1 (fun s i => (j3 s i).imp_right fun v x i => ⟨y, u, rfl, v x i⟩) sl.1.1 (by rwa [show Leaf.d4 _ 6 = encW _ from rfl, I.real.de] at j2) e6⟩
#print axioms rec_slh
end CompiledCircuits.Cfg
