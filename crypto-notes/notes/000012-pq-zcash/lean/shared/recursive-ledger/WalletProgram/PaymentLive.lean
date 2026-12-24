import WalletProgram.BuiltAnswers
/-! LIVE, device half of a payment, on linkK: a card that the device gave, a built plan: it answers, the pages read, the host keeps the answer. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks List
attribute [local irreducible] FixedLane.prim TransparentLane.laneMsg Codec.toLE
theorem join_made {S : Setup} {occ w br R z y} (h : dv S occ w (br, .join R z) = some y) : ∃ b ∈ S.T.at? br, R.label.toNat % 256 = b.alg ∧ 2 ≤ R.t ∧ ∀ B ∈ S.T.rows, R.t.toNat ≤ B.tmax := by
  obtain ⟨b, m, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨m, f⟩ := Option.filter_eq_some_iff.1 m; obtain ⟨u, e, -⟩ := Option.map_eq_some_iff.1 h; refine ⟨b, m, beq_iff_eq.1 (Bool.and_eq_true_iff.1 f).1, ?_⟩
  simp only [Table.enrol, m, Option.bind_some, enrolK, enrolN, enrol, b.on, Bool.false_or, Option.ite_none_right_eq_some, Roster.cks, all_cons, Bool.and_eq_true, decide_eq_true_eq] at e
  refine ⟨e.1, fun B n => Nat.le_trans e.2.2.1.1.1.1.1.2 ?_⟩; rw [Table.dev]; generalize S.T.rows = l at n; induction n with
  | head => exact Nat.min_le_left .. | tail _ _ i => exact Nat.le_trans (Nat.min_le_right ..) i
variable {cf : Conf} {X : Xt} {st : Bool} {F} (O : DOk (S := setup cf X) F) (dq : cf.dq = X.b0.d) (off : ∀ k, cf.d.P.off k = false) {G : HushGames.Env (netW cf X)} {U : Univ (linkK cf X st).prog}
include O dq off
theorem card_made (al : X.b0.alg < 256) {p q s d y} (h : Drew0 U G p q s (.card d, y)) : ∃ x : Ac, x.Ok (setup cf X) ∧ G.seeds[p]? = some x.s ∧ d = cdOf cf X x ∧
    SingleDevice.algOf x.c = X.b0.alg ∧ x.c.n < 256 ∧ ∀ B ∈ cf.tb.rows, x.c.t.toNat ≤ B.tmax := by
  obtain ⟨-, w, m, c, pg, -, h, -⟩ := h; obtain ⟨_, -, t⟩ := (specK off).dev h; obtain ⟨g, q⟩ := q; have z l : ∀ k ∈ (TransparentLane.single FixedLane.prim (sdK cf X w).sn l).keys, (W4.ofNat k).toNat = k := forall_mem_singleton.2 (W4.toNat_ofNat (O.pk ..))
  replace t := t.text; cases q <;> replace h := Option.map_eq_some_iff.1 h <;> obtain ⟨⟨u, ⟨c, en, v⟩⟩, h, k⟩ := h <;> cases k <;> obtain ⟨⟨a, r⟩, f, j⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨rfl, k⟩ := mkCd_inv (dqs O dq g) j <;>
    obtain ⟨b, mb, i⟩ := SingleDevice.inv (dvK f) <;> obtain ⟨e1, e2⟩ := O.same mb <;> dsimp only at k
  · obtain ⟨l, -, i⟩ := i; rw [e1, e2] at i; obtain ⟨i1, i2⟩ := Prod.mk.inj (SingleDevice.Ans.card.inj (Prod.mk.inj i).2); dsimp only at i1 i2
    refine ⟨_, (okAcct O l).1, m, by rw [k, map_congr_left (z _), map_id', i2, i1, show (cf.for g 0).dq = _ from dq]; rfl, W4.toNat_ofNat (Nat.lt_trans al (by decide)), Nat.lt_of_sub_eq_succ rfl, fun B n => ?_⟩
    have v := O.ok.tab.1; simp only [Table.ok, Bool.and_eq_true, all_eq_true] at v; replace v := v.1.1 B n; simp only [Branch.ok, Bool.and_eq_true, decide_eq_true_eq] at v; exact Nat.le_trans v.1.1.1.1.1.1 v.1.1.1.1.1.2
  · have o := (okN O e1 t i).1; have := small O.pre o; obtain ⟨_, m', a1, a2, a3⟩ := join_made (dvK f); cases mb.symm.trans m'; obtain ⟨-, -, i⟩ := i; obtain ⟨i1, i2⟩ := Prod.mk.inj (SingleDevice.Ans.card.inj (Prod.mk.inj i).2); dsimp only at i1 i2
    refine ⟨_, o, m, ?_, (ite_eq_left (by omega)).trans ((ite_eq_left a2).trans (a1.trans e2)), by omega, a3⟩
    rw [k, i2, i1, e1, show (cf.for g 0).dq = _ from dq]; simp only [specK, askK, zOf, cdOf, akOf, acN, Roster.card, Bool.false_eq_true, ite_false, append_nil, Option.toList_some, flatMap_cons, flatMap_nil]; rfl
omit O dq off in
theorem good_box (eo : cf.d.eo = false) {a b : Ora} {k p rd rd' d r o} (h : good cf a k p rd d r = true) (ky : ∀ y ∈ k[p.act.acct]?, ∀ e ∈ y.ks[d.c.place]?, e.1 = d.c.key)
    (v : ∀ e ∈ sigsK (req o k p rd d) r, b.lok e = true ∧ ∀ g, b.ver e.1 e.2 g = true) : good cf b k p rd' d r = true := by
  obtain ⟨y, m, h⟩ := (Option.any_eq_true ..).1 h; refine (Option.any_eq_true ..).2 ⟨y, m, ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq, all_eq_true, Option.any_eq_true, ver, eo, Bool.false_eq_true, ite_false] at h ⊢; obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun n u => ?_⟩, h6⟩, fun s u => ?_⟩
  · obtain ⟨e, i, -⟩ := h5 n u; exact ⟨e, i, ky y m e i ▸ (v (d.c.key, n) (mem_append_left _ (mem_map.2 ⟨_, h3 ▸ mem_map_of_mem u, rfl⟩))).2 _⟩
  · obtain ⟨n, i, j, -⟩ := h7 s u; obtain ⟨_, -, e⟩ := mem_map.1 (h6 ▸ mem_map_of_mem (f := Prod.fst) u); refine ⟨n, i, j, (v _ (mem_append_right _ (mem_flatMap.2 ⟨s, u, mem_map.2 ⟨n, Option.mem_toList.2 (by rw [h2]; exact i), by rw [← e]⟩⟩))).1⟩
theorem pay_live (L : LiveOk cf X) (sl : SlhOk FixedLane.prim) (al : X.b0.alg < 256) {D} (nc : Safe.NC cf.d.o.H (zero cf.d.o) D) {u q s d y} (cd : Drew0 U G u q s (.card d, y)) {g a k ch x i pl co p}
    (h : ((linkK cf X st).fn g).build a k ch x i pl co = some p) (ka : k[x.acct]? = some d.k) (sb : meanD cf d.k p ⊆ D) (qu : p.quo.all (·.contains d.c.place) = true)
    (zk : ∀ z ∈ p.sec, (d.c.single = false → d.k.zk ≠ []) ∧ 0 ∉ z.ins.map (·.id)) : ∀ w ∈ G.seeds[u]?, ∀ c r o rd co', ∃ pg v sg z, (linkK cf X st).dev w (c, .press r (req o k p rd d)) co' = some (pg, .pressed r v, sg) ∧
      OnceLinks.read (setup cf X) pg = some z ∧ ∀ e hs l pf rd', sg ⊆ l → good cf ((linkK cf X st).ora e hs l pf) k p rd' d v = true := fun w m c r o rd co' => by
  obtain ⟨_, m', ow, -⟩ := card_of O dq cd; obtain ⟨t, ok, m'', rfl, md⟩ := card_made O dq off al cd; cases m.symm.trans m'; cases m.symm.trans m''
  have z1 : ∀ z ∈ p.sec, t.zk ≠ [] ∧ 0 ∉ z.ins.map (·.id) := fun z n => by
    cases e : t.c.single; exact ⟨(zk z n).1 e, (zk z n).2⟩; exact ⟨(ok.one e).2.2.1, (zk z n).2⟩
  obtain ⟨pg, v, e, rd0⟩ := built_answers L nc O.pre.num h ok md ka sb z1 c o rd co'; obtain ⟨z, rd0⟩ := Option.isSome_iff_exists.1 rd0
  refine ⟨pg, v, _, z, Option.map_eq_some_iff.2 ⟨_, e, rfl⟩, rd0, fun E hs l pf rd' sub => ?_⟩; obtain ⟨h0, pm, -⟩ := build_sane h; obtain ⟨fm, -⟩ := build_firm h; obtain ⟨rfl, -, ne, -⟩ := build_act h0
  simp only [Pl.firm, Bool.and_eq_true, Option.all_eq_true, ka, Option.any_some] at fm
  have gd := good_complete (cf := cf.for c 0) (a := { o with ver := fun _ _ _ => true, lok := fun _ => true }) sl (fun _ => ite_eq_right (by rw [show (cf.for c 0).d.eo = false from L.eo]; nofun)) ⟨ow.1, ow.2, ow.3, ow.4, ow.5⟩ ka (fun _ => rfl) qu
    (fun j n => by
      obtain ⟨z, a1, -⟩ := mem_flatMap.1 n; obtain ⟨-, -, -, c2⟩ := ok.z (z1 z (Option.mem_toList.1 a1)).1; exact (List.getElem?_eq_some_iff.1 c2).1)
    ⟨Decidable.or_iff_not_imp_right.2 fun n => ?_, fun y n => (fm.2 y n).2⟩ (fun B n q _ => by simp only [SReq.msg, msgOf, Hd.m, ChainCircuits.u, ChainCircuits.uN, Table.dev_on B n, parOf, Conf.for, off, and_self]) e
  · refine good_box L.eo gd (fun _ n _ j => by cases ka.symm.trans n; cases ok.own.symm.trans j; exact ok.key.symm) (o := o) fun y n => ?_
    change (oraK ..).lok y = true ∧ ∀ g, (oraK ..).ver y.1 y.2 g = true; unfold oraK; cases Eg.lie E <;> exact ⟨contains_iff_mem.2 (sub n), fun _ => contains_iff_mem.2 (sub n)⟩
  have nz : p.ins (cf.for g.grp g.born) ≠ [] := fun j => ne (map_eq_nil_iff.1 (Perm.eq_nil (pm.symm.trans (.of_eq j))))
  have se : p.sec.toList.flatMap (·.ins.map (coinW ·.id)) = [] := by revert n; cases p.sec; exact fun _ => rfl; rename_i z; simp only [Option.toList_some, flatMap_singleton, secLeaves]; cases z.ins <;> simp [eraseDups_cons]
  rw [Pl.ins, se, append_nil] at nz; cases pp : p.plan; rw [pp] at nz; exact (nz rfl).elim
  obtain ⟨_, j⟩ := Option.isSome_iff_exists.1 (fm.2 _ pp).2; replace j := (Option.ite_none_right_eq_some.1 j).1; simp only [SReq.cks, all_cons, Bool.and_eq_true, Conf.of, Conf.for, off, Bool.false_or] at j
  refine (Bool.or_eq_true_iff.1 j.2.2.1).resolve_right fun j => nz ?_; simp only [pp, Option.toList_some, flatMap_singleton, SReq.acts, map_eq_nil_iff, filter_eq_nil_iff, mem_flatMap, all_eq_true] at j ⊢
  rintro a ⟨c, u, v⟩; have := j c u a v; simp_all
omit dq off in
/-- LiveOk from what Set has (at, par, AuOk), the lane's branch and two dials -/
theorem liveOk_of (la : DevicePress.Lawful cf.d.o cf.tb) (vs : ∀ V ∈ DefaultFormat.all cf.tb.tab, 0 < V.s.t) (cc : cf.d.ccs = []) (eo : cf.d.eo = false) (h : ∀ l, let b := OnceLinks.br (setup cf X) l
    FixedLane.br (l + 1) = b.par.branch.toNat ∧ cf.tb.at? (cf.at l).P.branch = some b ∧ b.par = (cf.at l).P ∧ if cf.d.sp = 0 then b.au = .sc ∨ b.au = .recSig ∧ b.cc = false else b.au = .spread ∧ cf.d.sp = b.r) : LiveOk cf X :=
  ⟨O.ok, la, vs, cc, eo, fun l => by
    obtain ⟨a, m, p, u⟩ := h l; refine ⟨p ▸ a, _, m, p, (O.same m).1, (O.same m).2, ?_⟩; have v := la.ok; simp only [Table.ok, Bool.and_eq_true, all_eq_true] at v; replace v := v.1.1 _ (at_mem m)
    simp only [Branch.ok, Bool.and_eq_true] at v; have v1 := v.1.1.1.1.2; have v2 := v.1.1.2; generalize OnceLinks.br _ l = b at u v1 v2; clear * - u v1 v2
    split at u <;> rename_i e; rcases u with u | u <;> simp_all; simp_all⟩
omit O dq off in
theorem meanD_tg (a p) : Safe.Tg (meanD cf a p) := by unfold meanD DevicePress.meanC PS.fpC; tg
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.pay_live
#print axioms WalletNet.PlanLaws.meanD_tg
#print axioms WalletNet.PlanLaws.liveOk_of
