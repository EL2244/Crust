import WalletProgram.KeyPhaseAnswers
/-! Group laws of the key phase on linkK: keyR, shw, enrol. -/
variable [WalletNet.Prims]
namespace LedgerRules.ChainCircuits.SingleDevice
open LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress
theorem made_of {net o T KL c occ sn br k en y} (h : device net o T (fun _ => KL) c occ sn br (.view k en) = some y) : ∃ B ∈ T.at? br, Made net (fun _ => KL) sn o B k := by
  obtain ⟨B, m, -⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨m, u⟩ := Option.filter_eq_some_iff.1 m
  simp only [Ask.alg, Ask.card, Option.all_some, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at u; exact ⟨B, m, u.1, u.2.2.1, fun s => u.2.2.2.resolve_left (by simp [s])⟩
theorem join_z {net o T KL c occ sn br} {R : Roster W4} (h : R.lz = zero o) (z z') : device net o T KL c occ sn br (.join R z) = device net o T KL c occ sn br (.join R z') := by
  simp only [device, Ask.alg, Ask.lq, Ask.card, Table.enrol, enrolK, enrolN, h, beq_self_eq_true, Bool.or_true, Bool.true_or, ite_true]
end LedgerRules.ChainCircuits.SingleDevice
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.Safe
theorem roster_eq {S : Setup} {a s R R' z z'} (g : Good S a) (P : Pre S) (p : ((acN S s R z).calls S).Sub a) (q : ((acN S s R' z').calls S).Sub a) (l : R.ks.length ≤ 2 ^ S.b0.d) (l' : R'.ks.length ≤ 2 ^ S.b0.d)
    (e : (many S (R, z)).au = (many S (R', z')).au) : R = R' := by
  obtain ⟨t, r, w⟩ := au_eq g P (inC p) (inC q) e; have v := (g.nc.args (p.D (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (q.D (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) w).2; simp only [cons.injEq] at v
  have d (z : Ac) (p : (z.calls S).Sub a) := append_subset.1 (append_subset.1 (append_subset.1 p.D).2).2
  have c (z : Ac) (p : (z.calls S).Sub a) k (m : k ∈ z.ks) : (DomainTagNumber.kl, [k.1, k.2]) ∈ a.D := (d z p).1 (.tail _ (mem_append_right _ (mem_map_of_mem m)))
  have nz (z : Ac) (p : (z.calls S).Sub a) : zero S.o ∉ (z.quo S).lv S.o := fun m => let ⟨k, m, e⟩ := mem_map.1 m; g.nc.ne (c z p k m) e
  have k := root_inj g.nc _ (d _ p).2 (d _ q).2 (nz _ p) (nz _ q) ((length_map ..).symm ▸ l) ((length_map ..).symm ▸ l') r
  have k : R.ks = R'.ks := ext_getElem ((length_map ..).symm.trans ((congrArg length k).trans (length_map ..))) fun n h1 h2 => by
    have j := congrArg (·[n]?) k; simp only [Quo.lv, Ac.quo, acN, getElem?_map, getElem?_eq_getElem h1, getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] at j
    have := (g.nc.args (c _ p _ (getElem_mem h1)) (c _ q _ (getElem_mem h2)) j).2; simp only [cons.injEq, and_true] at this; exact Prod.ext this.1 this.2
  cases R; cases R'; cases v.1; cases v.2.1; cases v.2.2; cases t; cases k; rfl
end LedgerRules.HushGames.OnceLinks
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks List
variable {cf : Conf} {X : Xt} {st : Bool} {F} (O : DOk (S := setup cf X) F) (dq : cf.dq = X.b0.d) (off : ∀ k, cf.d.P.off k = false) {G : HushGames.Env (netW cf X)} {U : Univ (linkK cf X st).prog}
  (rw' : ∀ l, cf.tb.at? (cf.d.sel (cf.d.hi l)).P.branch = some (OnceLinks.br (setup cf X) l)) {γ : Grp (netW cf X)}
include O dq
theorem law_keyR {Y a} (I : U.In Y) (g : OnceLinks.Good (setup cf X) a) (sb : (callsK (specK (st := st) off) F G Y).Sub a) {b r r' p p' d d'} (u : ConsentProgram.Gave (linkK cf X st) U G p d) (u' : ConsentProgram.Gave (linkK cf X st) U G p' d')
    (f : ((linkK cf X st).fn0 γ.gp b).fit r d = true) (f' : ((linkK cf X st).fn0 γ.gp b).fit r' d' = true) (e : many (setup cf X) ((linkK cf X st).ro γ.gp r) = many (setup cf X) ((linkK cf X st).ro γ.gp r')) :
    ((linkK cf X st).fn0 γ.gp b).keysR r = ((linkK cf X st).fn0 γ.gp b).keysR r' :=
  let ⟨_, _, _, u⟩ := u; let ⟨_, _, _, u'⟩ := u'
  law_ksi O dq off I g sb (.inl ⟨⟨γ.gp, b, 0, 0⟩, r, d, _, _, _, _, f, rfl, u⟩) (.inl ⟨⟨γ.gp, b, 0, 0⟩, r', d', _, _, _, _, f', rfl, u'⟩) ((lawK_many dq ⟨γ.gp, b, 0, 0⟩ r).trans ((congrArg ([·]) e).trans (lawK_many dq ⟨γ.gp, b, 0, 0⟩ r').symm))
/-- if r has n keys, one per group member, a drawn enrol for r is answered with a card d that fits r for every b -/
theorem law_enrol {Y a} (I : U.In Y) (g : OnceLinks.Good (setup cf X) a) (sb : (callsK (specK (st := st) off) F G Y).Sub a) {p q v y R r} (n : r.ks.length = γ.mem.length) (t : γ.t < 2 ^ 64)
    (h : Drew U G p q (.enrol γ.label v γ.t γ.mem.length) y) (e1 : (linkK cf X st).prog.ros q = some R) (e : many (setup cf X) R = many (setup cf X) ((linkK cf X st).ro γ.gp r)) (u : U.rq p (γ.gp, .enrol r)) :
    ∃ d y, ConsentProgram.Ans (linkK cf X st) G p (γ.gp, .enrol r) (.enrol γ.label v γ.t γ.mem.length) (.card d, y) ∧ ∀ b, ((linkK cf X st).fn0 γ.gp b).fit r d = true := by
  obtain ⟨x, -, ox, -, -, x1⟩ := card_ac (V := specK off) O I h.1 (.inr rfl); replace x1 := (x1 _ _ _ _ rfl).2.2.2.2
  obtain ⟨u', s, m, co, pg, wc, d, rd⟩ := h.1; obtain ⟨g', q⟩ := q; cases q <;> cases e1; rename_i r'; replace e := (many_ro ..).symm.trans (e.trans (many_ro ..))
  have ac {g r} (u : U.rq p (g, .enrol r)) := acS sb (mem_append_right _ (mem_filterMap.2 ⟨_, mem_flatMap.2 ⟨_, I.rq u, mem_flatMap.2 ⟨s, Option.mem_toList.2 m, mem_map_of_mem (I.word wc)⟩⟩, rfl⟩))
  replace d := Option.map_eq_some_iff.1 d; obtain ⟨⟨_, cd⟩, d, k⟩ := d; cases k; obtain ⟨_, j, -⟩ := Option.bind_eq_some_iff.1 d; obtain ⟨_, mb, i⟩ := SingleDevice.inv (dvK j); obtain ⟨-, ⟨_, ck⟩, -⟩ := i
  simp only [Roster.cks, (O.same mb).1, all_cons, Bool.and_eq_true, decide_eq_true_eq] at ck
  have E : r'.r (cf.for g' 0) = r.r (cf.for γ.gp 0) := roster_eq g O.pre (ac u') (ac u) ck.1.1.2 (Nat.le_trans (Nat.le_of_eq (n.trans (x1.trans ox.n))) ox.le.2) (congrArg Key.au e)
  have D : dEnrol (cf.for γ.gp 0) (sdK cf X s) r = dEnrol (cf.for g' 0) (sdK cf X s) r' := by
    have ks : r'.ks = r.ks := congrArg (·.ks) E; unfold dEnrol Ro.lk; rw [E, ks]; split <;> rename_i z
    · unfold dev; rw [SingleDevice.join_z (o := (cf.for γ.gp 0).d.o) (z.trans O.z.symm) _ (r'.tx (cf.for g' 0))]; rfl
    · have w {c : Conf} {y : Ro} (z : (y.r c).lz ≠ .z) : (many (setup cf X) (y.r c, y.tx c)).z = y.tx c := by
        rw [many]; dsimp only; refine Option.filter_eq_some_iff.2 ⟨rfl, ?_⟩; rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact ⟨z, Eq.symm (if_neg fun h => z (if_pos h))⟩
      have tx := Option.some.inj ((w (E ▸ z)).symm.trans ((congrArg Key.z e).trans (w z))); rw [tx, show r'.zk = r.zk from congrArg (·.keys) tx]; rfl
  exact ⟨cd, [], fun _ m' _ => by cases m.symm.trans m'; exact ⟨_, congrArg (Option.map _) (D.trans d), rd⟩, fun _ => enrol_fits (cf := cf.for γ.gp 0) (dqs O dq _) t n (D.trans d)⟩
include rw'
theorem law_shwG (n2 : 2 ≤ γ.mem.length) {b r d p j} (J : j % 4 ≠ 3) (f : ((linkK cf X st).fn0 γ.gp b).fit r d = true) (u : ConsentProgram.Gave (linkK cf X st) U G p d) : let a := (many (setup cf X) ((linkK cf X st).ro γ.gp r)).au
    ConsentProgram.ShwAt (linkK cf X st) U G j γ.gp (((linkK cf X st).fn0 γ.gp b).keysR r) a (false, a) (((linkK cf X st).fn0 γ.gp b).cdAcct d) p d := by
  obtain ⟨k1, k2, _, -, k3, k4, -⟩ := fit_spec f; have k := lawK_many (st := st) dq ⟨γ.gp, b, 0, 0⟩ r; replace k1 : ConsentProgram.Fn.keysR ((linkK cf X st).fn0 γ.gp b) r = [d.k] := k1
  rw [show ConsentProgram.Fn.keysR _ r = _ from k1] at k; rw [← (cons.inj k).1, k1]; have n : d.c.n = γ.mem.length := by rw [k3]; exact k4
  have n1 : (γ.mem.length == 1) = false := by simp; omega
  rw [show ConsentProgram.Fn.cdAcct ((linkK cf X st).fn0 γ.gp b) d = 0 from (if_neg (by show ¬(γ.mem.length == 1 && _) = true; simp [n1])).trans k2]
  obtain ⟨⟨g, q⟩, _, _, h, -⟩ := u; obtain ⟨s, m, o, -⟩ := card_of O dq h; obtain ⟨-, _, m', c, pg, -, h, -⟩ := h; cases m.symm.trans m'
  have ⟨y, v⟩ : ∃ y, dev (cf.for g 0) (sdK cf X s) (br0 (cf.for g 0)) (.view d.c d.en) = some y := by
    cases q <;> replace h := Option.map_eq_some_iff.1 h <;> obtain ⟨⟨u, v⟩, h, k⟩ := h <;> cases k <;> obtain ⟨⟨_, w⟩, -, j⟩ := Option.bind_eq_some_iff.1 h <;> cases (mkCd_inv (dqs O dq g) j).1 <;> rw [mkCd] at j <;> split at j <;> first | exact ⟨_, ‹_›⟩ | cases j
  obtain ⟨_, b1, mk⟩ := SingleDevice.made_of (dev_inv v); obtain ⟨_, b2, tg, -⟩ := SingleDevice.tag_inv (dev_inv v) rfl; cases (at0 O g).symm.trans b1; cases (at0 O g).symm.trans b2
  refine ⟨0 + 16 * (j % 16), congrArg (Option.map _) (show findIdx? _ [d.k] = some 0 by simp [AK.key]), fun l tip co => ?_⟩
  obtain ⟨z, e, zk⟩ : ∃ z, addr cf [d.k] l tip (0 + 16 * (j % 16)) co = some (0, z) ∧ z.kind ≠ 3 := by
    rw [addr, show (0 + 16 * (j % 16)) % 16 = 0 by omega]; refine ⟨_, rfl, ?_⟩; split <;> first | (rename_i a b c; simp only [imp_false] at a b c; omega) | exact nofun
  obtain ⟨e1, e2⟩ := O.same (rw' l); have S := shw_ans (st := st) (g := γ.gp) (d := d) m e (rw' l) (by unfold DevicePress.Made at mk ⊢; rw [e1, e2]; exact mk) (by rw [e1]; exact tg) (by rw [k3]; simp [DefaultFormat.lim, Ro.card]) (absurd · zk)
  rw [e1, n, n1, show d.c.avk cf.d.o (setup cf X).b0.d (sd (setup cf X) s) = d.k.au by rw [o.au, show (cf.for g 0).dq = _ from dq]; rfl] at S; exact ⟨z, e, fun _ => S, forall_mem_singleton.2 (.head _)⟩
theorem lawGr_gives (tg : ∀ t h r, Safe.Tg ((F.N t).aC h r)) : Gives (callsK (specK off) F) fun G U => ∀ γ ∈ G.grps, ConsentProgram.LawGr (linkK cf X st) U G (· % 4 ≠ 3) γ :=
  ⟨fun _ _ => calls_wf tg, fun G ms _ w s g γ m => have i := of_in G ms
    ⟨fun h a e ⟨_, _, _, f, k⟩ => let ⟨_, _, _, _, _, n, t⟩ := fit_spec f; law_enrol O dq off i g s ((congrArg (·.1.ks.length) k).trans n) t h a e, law_keyR O dq off i g s,
      law_shwG O dq rw' (by simp only [HushGames.Env.wf, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at w; exact (w.2 γ m).1.2)⟩⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.lawGr_gives
#print axioms WalletNet.PlanLaws.law_enrol
#print axioms WalletNet.PlanLaws.law_keyR
#print axioms WalletNet.PlanLaws.law_shwG
