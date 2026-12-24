import PlainWords.BytesToStatements
import LedgerRules.RegistryServiceChild
import ServiceChild.WitnessDecode
import ServiceChild.ServiceChild
/-! History for BOTH leaves, at an anchor of a chain of the model: goodH and its service join, read in plain words. -/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option linter.deprecated false
namespace PlainRecursion
open LedgerRules.ChainCircuits Kit CompiledCircuits CompiledCircuits.DerivationTables LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.Safe List
variable {z : Fs} {key : W4} {sv : AdQ} (t : recOk testCfg z key = true) (k : svOk testCfg z sv = true)
include t k
attribute [local irreducible] ServiceTables.checkAsk ServiceTables.okAll ServicePolyTest.omOk Rel.checkCL glueC Cfg.DecSK Cfg.Chains recOk DerivationTables.Tree Dec LostC DerivationTables.cal rt cE vin pin FrameRows.GoodFrame Files H Kit.chid ByteBridge.hash CachedHistory.Val CachedHistory.Kid kaB LedgerRules.ChainCircuits.finB
/-- the two events, each for ONE ideal cipher on the slice and with its own bound -/
theorem rare {Q : ℕ} (q : Q ≤ 2 ^ 131) : let R := fun (E : Cfg.Lg → Prop) (b : ℕ) => TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ E ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ b) + 1 / 2 * Q ^ 2 / 2 ^ 256)); R (Cfg.AllK chid) 160 ∧ R (Cfg.AllSK chid) 140 := by
  have u := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 k).1; rw [← show testCfg.chid = Kit.chid from chid_eq]
  exact ⟨(dial t).2 Q q, TowerProofs.Ideal.rare _ (fun _ => id) fun A b => (TowerProofs.Ideal.PrC_empty ..).trans_le (ServiceTables.child_know (pk := testCfg.chid) (Bool.and_eq_true_iff.1 u.1).2 ((ServicePolyTest.omOk_eq _).symm.trans u.2) q A b)⟩
/-- G = a log of the slice with both events that holds the calls of ids 1, 3, 5; tb, ts = the tables decoded from it; their calls are well formed (Fine, svL_wf). vs, as = views and anchors of a chain whose calls D holds (Ctx); setOf .. f = its file of epoch f.
    A break, or: on each table of id 5 or 10 whose anchor lifts to an anchor a of the chain, each used spend has its nullifier in no file from its birth to e - 1. -/
theorem absent {G} (g : Cfg.AllK chid G) (g' : Cfg.AllSK chid G) : ∃ tb, ∃ ts : Cfg.Asg → _, ∀ l y, Tree testCfg z l G y → (∀ w, (3, w) ∈ l → Logs G w) → ((Dec testCfg z tb l G ∧ Fine testInst.x.o ChildRows.KA0 (DerivationTables.cal testCfg z testInst tb l)) ∧ ∀ w, (3, w) ∈ l → testCfg.DecSK G (w ∘ sv.hm.c) (ts w)) ∧
    ∀ D vs as a, let o := testInst.o; DerivationTables.cal testCfg z testInst tb l ++ cal z l ⊆ D → (∀ w, (3, w) ∈ l → testCfg.svL rfl (ts w) ⊆ D) → Ctx o testCfg.P 13 8 5 D vs as → Can o testCfg.P as a →
    (¬ NC o.H (zero o) D ∨ ¬ NC testInst.x.o.H (zero o) (rt testInst.x.o ChildRows.KA0 D) ∨ LostC testCfg z l) ∨ ∀ s ∈ l, s.1 = 5 ∨ s.1 = 10 → let (x, w) := decV z s; ∀ y, VOut x w y → Lifted (lifts ((steps z l).flatMap (·.base))) a x.anc →
      ∀ q ∈ qs x w, q.1 → q.2.sp → ∀ f, birth q.2 ≤ f → f < w.e → nf (mk q.2) f ∉ setOf testCfg.P false vs f.toNat := by
  rw [← show testCfg.chid = Kit.chid from chid_eq] at g g'; obtain ⟨tb, h⟩ := goodH t rfl g
  obtain ⟨k, e⟩ := Bool.and_eq_true_iff.1 k; obtain ⟨-, -, e3, -⟩ := of_decide_eq_true e; rw [e3] at h
  choose! ts T using fun w (r : DerivationTables.Rows z.b z.d.xb 3 w ∧ Logs G w) => Cfg.s_know (c := testCfg) rfl (h_nat true) k g' w r.1.1 (fun j l => ⟨r.2 j l (r.1.2.1 j l).1, (r.1.2.1 j l).2⟩) r.1.2.2
  refine ⟨tb, ts, fun l y r lg => ?_⟩; replace T := fun w m => T w ⟨by unfold DerivationTables.Tree at r; exact (r.1 _ m).1.2, lg w m⟩
  refine ⟨⟨(h l y r).1, fun w m => (T w m).1⟩, fun D vs as a u y c k => Classical.or_iff_not_imp_left.2 fun n s m i => ?_⟩
  have sv : ∀ w, (3, w) ∈ l → Svc testCfg z.e testInst (rt testInst.x.o ChildRows.KA0 D) w := fun w m => Cfg.kid_rt (T w m).2 (y w m)
  simp only [not_or, not_not] at n; obtain ⟨nc, nx, nl⟩ := n; obtain ⟨u, u'⟩ := append_subset.1 u
  obtain ⟨-, -, -, -, lf, two⟩ := ((h l _ r).2 D vs as (fun _ _ => true) (fun _ _ => false) (fun _ _ => false) nc nx u c sv fun _ _ _ _ _ _ => rfl).resolve_left nl
  have p : .baseStep (.v (decV z s).1 (decV z s).2) ∈ steps z l := mem_flatMap.2 ⟨_, mem_map_of_mem (mem_filter.2 ⟨m, decide_eq_true (by omega)⟩), by obtain ⟨_, _⟩ := s; rcases i with rfl | rfl <;> exact .head _⟩
  generalize decV z s = e at p; obtain ⟨x, w⟩ := e; intro _ v li q mq q1 q2 f f1 f2
  have ⟨hP, ⟨_, _, rn, an⟩, aD, fD, _⟩ := c; have hn : LedgerRules.Safe.NumInj testInst.o := opsQuad_num _ _ _ _
  have ac : LedgerRules.ChainCircuits.ancC testInst.o w.e w.rt w.hr w.sp ∈ D := u' (mem_append_left _ (mem_flatMap.2 ⟨_, p, .tail _ (.tail _ (.head _))⟩))
  have ea : x.anc = ancOf (val testInst.o) testCfg.P w.e w.rt w.hr w.sp := v.V1.1.trans (by simp only [ancOf, uN_eq, on1, oH (o := testInst.o) (t := LedgerRules.ChainCircuits.DomainTagNumber.an) (by decide)])
  obtain ⟨ls, l1, l2⟩ := (lift_iff (o := testInst.o)).2 li
  have k := k.low hP nc an aD ⟨ls, fun _ q => let ⟨i, p, q⟩ := mem_flatMap.1 q; lf (mem_flatMap.2 ⟨i, l1 p, q⟩), l2⟩ (by rw [ea, ancOf_eq hP]; exact nc.ne ac)
  have sem : Sem testInst.o testCfg.P vs as x.anc w.e (w.hist.take 8) := by
    obtain v | v | v := two x w (mem_flatMap.2 ⟨_, p, .head _⟩); exacts [sem_val (opsQuad_ord ..) hn (opsQuad_ends _ _ _ _) nc c v, fun _ r i b => by
      obtain ⟨j, le, lt, e1, e2⟩ := (ea ▸ k).opn hP hn nc rn an aD ac
      exact e1 ▸ Kid.tr (cv := true) (sv := false) hP (opsQuad_ord ..) hn (opsQuad_ends _ _ _ _) nc (lt.trans (by decide)) (fun _ y => fD (filesCQuad_mono _ le y)) (e2 ▸ v) i b, v]
  obtain ⟨j, j8, lo, l3, e⟩ := v.V8 q mq q1 q2 (UInt64.lt_of_le_of_lt f1 f2)
  simp only [Kit.port, Prod.mk.injEq] at e
  have jl : j < w.hist.length := by_contra fun n => by rw [getD_eq_default w.hist _ (by omega)] at e; exact nomatch e.1
  have := (sem k (w.hist.getD j ⟨[], [], [], []⟩) (by rw [getD_eq_getElem _ _ jl]; exact mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩) e.1 f.toNat
    (UInt64.le_iff_toNat_le.1 (UInt64.le_trans (e.2.2 ▸ l3 :) f1)) (UInt64.lt_iff_toNat_lt.1 f2)).1
  rwa [rw_eq, e.2.1, oe, wi.fin, UInt64.ofNat_toNat, fin_nf] at this
omit t k in
/-- the lists of fin meet the first two premises of absent, if their block calls lie in Cs and G is Cs as the history verifiers see it -/
theorem logs {ct ad B Cs G n l} (t : RecursiveGate.recAll testCfg z ct ad key = true) (s : RecursiveGate.Same Cs G) (i : n.id = 65) : let g := RecursiveGate.gtH testCfg z ct ad key; g.Lists (g.Blocks Cs) B n l → Tree testCfg z l G (RecursiveGate.uD n.d) ∧ ∀ w, (3, w) ∈ l → Logs G w := fun h => by
  have y := RecursiveGate.trH (tests t).2.1 (tests t).2.2.1 s h; refine ⟨?_, fun _ m => (y.1 _ m).2 rfl⟩
  obtain ⟨v, X, L, rfl, x, -⟩ := h; rw [i] at y ⊢; rw [← x.2.1.d]; exact y.tree
omit t k in
attribute [local irreducible] HiddenChild.text MaskedVerifierText.go HiddenChild.DecW ServiceTables.text IndexedVerifierText.go ServiceTables.DecW in
/-- on the log of logs, an inner proof decodes in one way only, so the tables tb and ts of absent are fixed by the log and the list -/
theorem decoded {Cs G} (s : RecursiveGate.Same Cs G) {c : CompiledCircuits.Cfg} {σ T T'} : (c.DecK G σ T → c.DecK G σ T' → T = T') ∧ (c.DecSK G σ T → c.DecSK G σ T' → T = T') := by
  unfold Cfg.DecSK; exact
  ⟨fun ⟨_, ⟨_, _, a, u, d⟩, p⟩ ⟨_, ⟨_, _, b, v, e⟩, q⟩ => by rw [p, q, d.one (MaskedVerifierText.go_one s.2.1 b a v u ▸ e)],
   fun ⟨_, ⟨_, _, a, u, d⟩, p⟩ ⟨_, ⟨_, _, b, v, e⟩, q⟩ => by rw [p, q, d.one (IndexedVerifierText.go_one s.2.1 b a v u ▸ e)]⟩
#print axioms decoded
#print axioms logs
#print axioms rare
#print axioms absent
end PlainRecursion
