import LedgerRules.CachedValLeaf
import ServiceChild.ClosedServiceTest
import ServiceChild.LowerStep
import ServiceChild.PolyTestEqual
import ServiceChild.ChildRowsPass
/-! The step below hv. Rows of the circuit file => the service child's relation => Chains, the chains that hs_keeps asks for (CachedHistory.Kid true). ONE cipher and one list of calls for both children (slices 0x332 (0x334) and 0x333 (0x335)); each child is given all Q calls. -/
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.AgreeCount CompiledCircuits.IndexedVerifierText LedgerRules.ChainCircuits.CachedHistory
variable {c : Cfg} {b : ByteArray} {cap j : ℕ} {p : Prog} {L : Lay} {gh g : Prog × Lay} {m : HiddenVerifierText.Map} {D : Lg} (h : c.ts = 1)
abbrev ox := (c.instQ h c.chid QuadByteHash.p12).x.o
/-- the ports in use have chains from (hr, KA0) by the calls of t -/
def Chains (o : LedgerRules.Ops W4) (q : List W4) (t : ChildRows.Tab) : Prop := ∀ hr (ports : Rows W4), ports.length = 8 → q = wordsQuad (LedgerRules.ChainCircuits.val o) hr ports → ∀ E, t.calls o ⊆ E →
  ∀ r ∈ ports, r.b (LedgerRules.ChainCircuits.val o) 0 = true → Srv o 13 E (r.n (LedgerRules.ChainCircuits.val o) 0) (r.w (LedgerRules.ChainCircuits.val o) 0) hr ChildRows.KA0
theorem wired_x {I : Inst} {pk Kp F} (w : WiredQuad I.o pk Kp F) : WiredQuad I.x.o pk Kp F :=
  ⟨w.lt, fun l xs => (x_other _ (by split <;> decide) _).trans (w.tree l xs), w.link, w.fin⟩
theorem wired : WiredQuad (ox h) c.chid QuadByteHash.p12 finB := wired_x (opsQuad_wired ..)
theorem dg_x (I : Inst) (k g x) : CachedHistory.hc I.x.o (CachedHistory.dg I.x.o k g x) = decW (cmpC realC 40 27 (encW k) (encW g) ⟨(encW ((LedgerRules.ChainCircuits.val I.o).n x)).a, 0, 0, 0⟩) := by
  simp only [CachedHistory.hc, CachedHistory.dg, Inst.x, ite_true, List.getD_cons_zero, List.getD_cons_succ]; generalize realC = f; rfl
theorem dg_ok (k g x) : CachedHistory.hc (ox h) (CachedHistory.dg (ox h) k g x) = ChildRows.dgB k g x := by
  have r := (c.instQ h c.chid QuadByteHash.p12).real
  rw [dg_x, ChildRows.dgB, ← r.de (ByteBridge.cmp ..), ByteBridge.cmp_eq, show (LedgerRules.ChainCircuits.val (c.instQ h c.chid QuadByteHash.p12).o).n x = ⟨x, 0, 0, 0⟩ from n2_quad c.nt c.chid c.chid QuadByteHash.p12 x 0]; generalize realC = f; rfl
theorem chains_of {σ : Asg} {q f} {t : ChildRows.Tab} (k : t.pk = c.chid ∧ t.Kp = QuadByteHash.p12) (e : ∀ i < 55, t.X i = ⟨σ (193 + i)⟩) (a : (ServiceTables.stm c.serv).Met f (limbsW q) σ)
    (u : (∀ j < 8, t.X (11 + 6 * j) = 0 ∨ t.X (11 + 6 * j) = 1) → t.Holds) : Chains (ox h) q t := by
  have a := a.2
  rintro hr ports l rfl E s
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ : ∃ a b c d e f g h, ports = [a, b, c, d, e, f, g, h] := match ports, l with | [_, _, _, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, _, _, rfl⟩
  replace a : (List.range 68).map (fun i => if i < 4 then σ (193 + i) else if (i - 4) % 8 < 6 then σ (193 + (6 + 6 * ((i - 4) / 8) + (i - 4) % 8)) else 0) = _ := a
  have n2 : ∀ x y, (LedgerRules.ChainCircuits.val (ox h)).n2 x y = ⟨x, y, 0, 0⟩ := n2_quad c.nt c.chid c.chid QuadByteHash.p12
  simp only [limbsW, wordsQuad, n2, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, encW, Leaf.D.l, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    Nat.reduceLT, Nat.reduceSub, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Nat.lt_irrefl] at a
  have d : ∀ b : Bool, (LedgerRules.ChainCircuits.val (ox h)).bits [b] = 0 ∨ (LedgerRules.ChainCircuits.val (ox h)).bits [b] = 1 := fun | false => .inl rfl | true => .inr rfl
  replace u := u fun j l => by rw [e _ (by omega)]; interval_cases j <;> simp only [Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.add_zero, a] <;> exact d _
  have y := fun a => @ChildRows.child_srv (ox h) t (k.1 ▸ k.2 ▸ wired h) (dg_ok h) u E s a
  have y := And.intro (y 0) <| And.intro (y 1) <| And.intro (y 2) <| And.intro (y 3) <| And.intro (y 4) <| And.intro (y 5) <| And.intro (y 6) (y 7)
  simp (disch := omega) only [ChildRows.w4, ChildRows.Tab.be, e, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, a, forall_const] at y
  have z : ∀ {b : Bool}, b = true → ((LedgerRules.ChainCircuits.val (ox h)).bits [b] == 1) = true := by rintro _ rfl; rfl
  simp only [List.forall_mem_cons]
  exact ⟨(y.1 <| z ·), (y.2.1 <| z ·), (y.2.2.1 <| z ·), (y.2.2.2.1 <| z ·), (y.2.2.2.2.1 <| z ·), (y.2.2.2.2.2.1 <| z ·), (y.2.2.2.2.2.2.1 <| z ·), (y.2.2.2.2.2.2.2 <| z ·), nofun⟩
variable (c) in
/-- T is decoded from D: one of at most 34 (4) words near the first tree of an accepted transcript -/
def DecSv (D : Lg) (μ : TowerField.K) (T : ℕ → ℕ → UInt64) : Prop := let t := ServiceTables.text c.serv; let l := AgreeCount.lv u0 (dec0 64) (rpM 6 μ u0); ∃ tr a f, (hf t).fmt.Acc (· ∈ D) () (TowerProofs.CellExtract.norm (go t (ServiceTables.Ar c.serv) t.sp 0 []) default) [] tr a ∧
  (∃ u ∈ ((hf t).fmt.tabs (· ∈ D) () tr)[0]?, l.Cand ptE 7 (l.orc [u] 0) f) ∧ T = (ChildRows.tabOf 12 c.chid [] ((ServiceTables.RH c.chid).W f)).T
variable (c) in
/-- the table as a function of its decoded words (calls read no port word) -/
def tabSv (T : ℕ → ℕ → UInt64) : ChildRows.Tab := ⟨4096, T, fun _ => 0, c.chid, QuadByteHash.p12⟩
theorem slice (u lf : TowerField.K) : Slice u lf ↔ lf = 0x1b00000040 ∧ (u.toNat / 2 ^ 48 = rung(0x332, 0x334) ∨ u.toNat / 2 ^ 48 = rung(0x333, 0x335)) := and_congr_right fun _ => by omega
theorem slice_ne {u lf : TowerField.K} (s : Slice u lf) : lf = 0x1b00000040 ∧ u ≠ 0 := ⟨s.1, by rintro rfl; exact absurd s.2 (by decide)⟩
variable (b cap L gh D) in
open RowChecker Leaf in
def DownSv (R : Rel Ck) : Prop := ∀ w, w 168 = 1#64 → (∀ i < cap, BK (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (blk w i)) → (glueC b).Sat w → ∃ T, c.DecSv D (ev w (gh.2.var 247)) T ∧ Chains (ox h) (R.port (LedgerRules.ChainCircuits.val (ox h)) (wit L decW w)) (c.tabSv T)
attribute [local irreducible] ServiceTables.text ServiceTables.checkAsk ServiceTables.okAll ServiceOmPolys.omOk ServicePolyTest.omOk HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk Rel.checkCL
theorem downSv {R : Rel Ck} (hN : R.Natural) (k : c.checkSv R b cap j p L gh m g = true) (d : ∀ {T cap find pv m p L}, ServiceTables.checkAsk (ServiceTables.SP c.chid) T cap find pv m p L = true → ServiceTables.DownC c.chid T cap m pv D) : DownSv b cap L gh D h R := fun w z1 z2 z3 => by
  simp only [checkSv, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at k
  obtain ⟨⟨⟨⟨k, k3⟩, sv⟩, -⟩, -⟩ := k
  have d := d k3
  obtain ⟨-, tr, a, x, f, ac, -, ab, ca, H⟩ := d.2 w ⟨z1, z2, tableC_holds z3⟩
  obtain ⟨f', r1, r2⟩ := hy_fun d.1
  have ec : cmpC realC = cmpC f' := by funext a b d e g; exact congrArg Prod.fst (real_graph _ _ _ _ _ _ _ (r2 _ _ _ _ _ fun s => absurd s.2 (by decide)))
  have r := (c.instQ h c.chid QuadByteHash.p12).x.real
  obtain ⟨_, _, ⟨-, -, rfl⟩, -, b3, b4⟩ := leaf_rows r1 ⟨r.de, r.ed, ec ▸ r.H, ec ▸ r.M, r.num, r.lt⟩ z1 z2 z3 hN k
  rw [List.take_of_length_le (List.drop_eq_nil_iff.1 b4)] at b3
  have px : ∀ i < 55, ChildRows.port x i = ⟨ev w (gh.2.var (193 + i))⟩ := fun i l => by rw [sv i l, ev_vr, ab i l]; rfl
  exact ⟨_, ⟨tr, a, f, ac, by rwa [IndexedVerifierText.L0, UInt64.ofBitVec.inj (px 54 (by omega))] at ca, rfl⟩, (chains_of h (t := ChildRows.tabOf 12 c.chid x _) (σ := fun i => ev w (gh.2.var i)) ⟨rfl, rfl⟩ px b3 H :)⟩
theorem downQv {R : Rel Ck} (hN : R.Natural) (k : c.checkQ R b cap j p L gh m g = true) (d : ∀ {T cap find pv m p L}, HiddenChild.checkAsk (HiddenChild.SP c.chid) T cap find pv m p L = true → HiddenChild.DownC c.chid T cap m pv D) : DownQ b cap L gh D h R := fun w z1 z2 z3 => by
  simp only [checkQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.cons.injEq, and_true] at k
  obtain ⟨⟨⟨⟨⟨⟨o, n⟩, k⟩, k3⟩, sv⟩, -⟩, -⟩ := k
  have d := d k3
  obtain ⟨-, tr, a, x, f, ac, -, ab, ca, H⟩ := d.2 w ⟨z1, z2, tableC_holds z3⟩
  obtain ⟨f', r1, r2⟩ := hy_fun d.1
  have ec : cmpC realC = cmpC f' := by funext a b d e g; exact congrArg Prod.fst (real_graph _ _ _ _ _ _ _ (r2 _ _ _ _ _ fun s => absurd s.2 (by decide)))
  have r := (c.instQ h c.chid QuadByteHash.p12).real
  obtain ⟨_, _, ⟨b1, -, rfl⟩, -, b3, b4⟩ := leaf_rows r1 ⟨r.de, r.ed, ec ▸ r.H, ec ▸ r.M, r.num, r.lt⟩ z1 z2 z3 hN k
  rw [List.take_of_length_le (List.drop_eq_nil_iff.1 b4)] at b3
  have px : ∀ i < 55, ChildWeights.port x i = ⟨ev w (gh.2.var (193 + i))⟩ := fun i l => by rw [sv i l, ev_vr, ab i l]; rfl
  replace H := fun b : ∀ j < 8, ev w (gh.2.var (204 + 6 * j)) = 0 ∨ ev w (gh.2.var (204 + 6 * j)) = 1 => holds_congr (fun i l => px i (by omega)) (H fun j l => by
    rw [px _ (by omega), show 193 + (11 + 6 * j) = 204 + 6 * j by omega]; exact (b j l).imp (congrArg _) (congrArg _))
  exact ⟨_, ⟨tr, a, f, ac, by rwa [MaskedVerifierText.L0, UInt64.ofBitVec.inj (px 54 (by omega))] at ca, rfl⟩, b1, inn_of h n o b3 H⟩
variable {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q)
include q hQ
/-- THE STEP below hv -/
theorem stepSv {R : Rel Ck} (hN : R.Natural) (k : c.checkSv R b cap j p L gh m g = true) : TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ DownSv b cap L gh (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) h R) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  have u := Bool.and_eq_true_iff.1 k
  (Ideal.Pr_mono _ fun _ => mt (downSv h hN k)).trans (ServiceTables.child_all (pk := c.chid) (Bool.and_eq_true_iff.1 u.1).2 ((ServicePolyTest.omOk_eq _).symm.trans u.2) mca_hcs q A hQ)
end CompiledCircuits.Cfg
#print axioms CompiledCircuits.Cfg.stepSv
