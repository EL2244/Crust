import WalletProgram.LinkDevice
import WalletProgram.UnconditionalLinkLaws
import LedgerRules.ProfileRefine
/-! The host's keys are issued cards'; an answer that it keeps is in the box (LawG); equal keys, one disk key (ksi). -/
variable [WalletNet.Prims]
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe
/-- one message, one account -/
theorem ran_one {o : Ops W4} {P Q : Par} {D au au' q q' r chk} (c : Cx o P D) (k : Q.Ok) (s : ChainCircuits.sign o Q byWord chk au q = some r) (a : Ran o P D (au, q)) (b : Ran o P D (au', q')) (t : q.tau = none) (t' : q'.tau = none)
    (e : q'.msg o P = q.msg o P) : au' = au ∧ q'.hd.m o P = q.hd.m o P := by
  obtain ⟨⟨_, a⟩, -⟩ := a; obtain ⟨⟨_, b⟩, -⟩ := b; simp only [t, t', Option.getD_none] at a b; simp only [SReq.msg, msgOf, u_on c.ok.on] at e
  obtain ⟨m, g⟩ := c.two (b.msg t') (a.msg t) e; obtain ⟨g1, g2⟩ := c.num.n2 g; have h := c.hd b.hd.1 a.hd.1 b.hd.2 a.hd.2 m; refine ⟨?_, m⟩
  have z := (Option.ite_none_right_eq_some.1 s).1; simp only [SReq.cks, k.on, all_cons, Bool.false_or, Bool.and_eq_true, all_eq_true, beq_iff_eq] at z; have z := z.2.2.2.2.2.2.2.1.2
  have n := length_pos_iff.2 (sign_some k s); have sh := a.hd.2; simp only [Hd.short, Bool.and_eq_true, decide_eq_true_eq] at sh
  have l {au ks} {q : SReq W4} (d : Dev o P D au q ks) i (u : i < q.cells.length) : q.lo + i < q.hd.As.length := let ⟨⟨_, v, _⟩, _⟩ := d.cell i _ (getElem?_eq_getElem u); (List.getElem?_eq_some_iff.1 v).1
  have l1 := l a _ (Nat.sub_one_lt_of_lt n); simp only [← UInt64.toNat_inj, UInt64.toNat_ofNat', SReq.hi] at g1 g2
  have n' : 0 < q'.cells.length := by omega
  have l2 := l b 0 n'; rw [h] at l2; obtain ⟨⟨x, x1, x2, x3, -⟩, x4, -⟩ := a.cell 0 _ (getElem?_eq_getElem n); obtain ⟨⟨y, y1, y2, y3, -⟩, y4, -⟩ := b.cell 0 _ (getElem?_eq_getElem n')
  rw [h, show q'.lo + 0 = q.lo + 0 by omega, x1] at y1; cases c.link x2.1 y2.1 (Option.some.inj y1)
  have w := (c.rk (x4 (.head _)) (y4 (.head _)) (x3.symm.trans y3)).2; have z := z _ (getElem_mem n); have := k.C
  generalize q.cells[0].blinds = i at *; generalize q'.cells[0].blinds = j at *; cases i; simp at z; omega; cases j; cases w
  exact (c.two (x4 (.tail _ (.head _))) (y4 (.tail _ (.head _))) (cons.inj w).1).1.symm
def secB (c : Cf W4 Bytes) (y : Nat) (z : Sec Bytes) (m : W4) (v : Int) (ls : List Nat) : List (Lane.Cl Nat) := let e := (z.tx c y m v 0).eff
  cSec c ((y, false, z), m, v) ++ (Lane.cMu c.P e ++ (Lane.hMu c.P e).toList.flatMap fun mu => ls.map fun l => (Lane.tMsg, [mu, l]))
theorem msgL_of {S : Setup} {a : Cs} {k : Key} {t y z m v ls l n} (up : S.c.up = W4.toNat) (B : secB S.c y z m v ls ⊆ a.B) (i : l ∈ ls) (h : laneMsg S.c y z m v l = some n) (e : t ∈ k.z)
    (j : l ∈ (view S.net S.o t k.vr).leaves.map (lw S.net)) : MsgL S a k (.ofNat n) m := by
  obtain ⟨B1, B⟩ := append_subset.1 B; obtain ⟨B2, B3⟩ := append_subset.1 B; simp only [laneMsg, Option.bind_eq_some_iff] at h; obtain ⟨-, -, cx, h1, mu, h2, h3⟩ := h
  refine ⟨t, e, _, mu, l, S.c.branch y, z.memo, n, (Lane.mu_lim B2).trans h2, ?_, (Lane.lim_h (B3 (mem_flatMap.2 ⟨mu, Option.mem_toList.2 h2, mem_map_of_mem i⟩))).trans h3, rfl, j⟩
  rw [← up]; exact ((sec_lim B1).2.1.trans h1).trans (by simp [Sec.tx, Lane.Tx.eff, h1])
end LedgerRules.HushGames.OnceLinks
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks List
attribute [local irreducible] FixedLane.prim TransparentLane.laneMsg Codec.toLE
variable {cf : Conf} {X : Xt} {st : Bool} {F} (O : DOk (S := setup cf X) F) (dq : cf.dq = X.b0.d) (off : ∀ k, cf.d.P.off k = false) {G : HushGames.Env (netW cf X)} {U : Univ (linkK cf X st).prog}
def akOf (S : Setup) (x : Ac) : AK := ⟨(x.key S).au, x.vr S, x.c.t.toNat, x.ks, x.zk⟩
theorem ak_key {S x} : (akOf S x).key = x.key S := by rw [akOf, AK.key, Ac.key, Ac.tx]; cases x.zk <;> rfl
theorem lam_of {n o t zk vr i} {l : List (Lane.In Nat Bytes)} (m : i ∈ l.map fun _ => 0) : let v := TransparentLane.view n o ⟨1, t, 0, 0, zk⟩ vr
    lamOf n v i ∈ v.leaves.map (TransparentLane.lw n) := by
  obtain ⟨_, -, rfl⟩ := mem_map.1 m; exact .head _
variable (G U) in
/-- keys that honest cards gave -/
def Crd (k : Ks) : Prop := let L := linkK cf X st
  (∃ g R d p q s y, (L.fn g).fit R d = true ∧ k = (L.fn g).keysR R ∧ Drew U G p q s (.card d, y)) ∨ ∃ g l p, (L.fn g).keys1 l = some k ∧ ∀ d ∈ l, ∃ q s y, Drew U G p q s (.card d, y)
variable (cf X F) in
def goodC (k : Ks) (p : Pl) : Cs := .join (k[p.act.acct]?.toList.map fun b => let q := p.plan.map (·.q)
  { D := q.toList.flatMap fun q => (0 :: (setup cf X).rowFrom).flatMap fun t => Safe.devC (F.N t).sc b.au q
    B := p.sec.toList.flatMap fun z => secB (setup cf X).c p.y z (txOf cf q p.sec) ((q.map (toInt ·.hd.vbal)).getD 0) ((secLeaves z).map (lamOf FixedLane.prim (b.lane cf.d))) })
variable (cf X st F) in
def planF (Y : Lst (linkK cf X st).prog) : Cs := .join (Y.st.flatMap fun x => x.2.s.core.toList.flatMap fun c => x.2.s.pend.map fun q => goodC cf X F c.k q.plan)
theorem planF_wf (t : ∀ t h r, Safe.Tg ((F.N t).aC h r)) (Y) : (planF cf X st F Y).Wf (setup cf X) := .join fun _ m => by
  simp only [mem_flatMap, mem_map] at m; obtain ⟨_, -, _, -, _, -, rfl⟩ := m; refine .join (forall_mem_map.2 fun _ _ => ⟨fun y m => ?_, nofun, fun y m => ?_, nofun⟩)
  · have := Safe.Tg_flat (fun _ => Safe.Tg_flat fun _ => Safe.devC_tg (t _) _ _) y m; unfold Safe.ledgerTag at this; omega
  · exact Nat.lt_trans (Safe.Sm_flat (fun _ => Safe.Sm_app (Safe.sm_sec _) (Safe.Sm_app Safe.sm_mu (Safe.Sm_flat fun _ => Safe.Sm_map))) y m) (by decide)
variable {Y a} (I : U.In Y) (g : Good (setup cf X) a) (sb : (callsK (specK off) F G Y).Sub a)
include O dq I
theorem card_ak {p q s d y} (h : Drew0 U G p q s (.card d, y)) : ∃ x ∈ acs (specK off) G Y, x.Ok (setup cf X) ∧ d.k = akOf (setup cf X) x := by
  replace h := drew (V := specK off) I h; obtain ⟨w, m, c, pg, _, h, -, A, -, t⟩ := h; obtain ⟨g, q⟩ := q; have z l : ∀ k ∈ (TransparentLane.single FixedLane.prim (sdK cf X w).sn l).keys, (W4.ofNat k).toNat = k := forall_mem_singleton.2 (W4.toNat_ofNat (O.pk ..))
  replace t := t.text; cases q <;> replace h := Option.map_eq_some_iff.1 h <;> obtain ⟨⟨u, v⟩, h, k⟩ := h <;> cases k <;> obtain ⟨⟨a, r⟩, f, j⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨rfl, k⟩ := mkCd_inv (dqs O dq g) j <;>
    obtain ⟨b, mb, i⟩ := SingleDevice.inv (dvK f) <;> obtain ⟨e1, e2⟩ := O.same mb
  · obtain ⟨l, -, i⟩ := i; rw [e1, e2] at i; have i := (Prod.mk.inj (SingleDevice.Ans.card.inj (Prod.mk.inj i).2)).1
    exact ⟨_, in1 m l, (okAcct O l).1, by rw [k, map_congr_left (z _), map_id', i, show (cf.for g 0).dq = _ from dq]; rfl⟩
  · refine ⟨_, mem_append_right _ (mem_filterMap.2 ⟨_, A, rfl⟩), (okN O e1 t i).1, ?_⟩; obtain ⟨-, -, i⟩ := i; have i := (Prod.mk.inj (SingleDevice.Ans.card.inj (Prod.mk.inj i).2)).1
    rw [k, i, e1, show (cf.for g 0).dq = _ from dq]; simp only [akOf, acN, Roster.card, Bool.false_eq_true, ite_false, append_nil, Option.toList_some, flatMap_cons, flatMap_nil]; rfl
theorem crd_ak {k : Ks} (h : Crd G U k) : ∀ b ∈ k, ∃ x ∈ acs (specK off) G Y, x.Ok (setup cf X) ∧ b = akOf (setup cf X) x := fun b m => by
  rcases h with ⟨_, R, _, _, _, _, _, f, rfl, d⟩ | ⟨_, l, _, e, d⟩
  · rw [show ConsentProgram.Fn.keysR _ R = _ from (fit_spec f).1] at m; exact mem_singleton.1 m ▸ card_ak O dq off I d.1
  · obtain ⟨n, f⟩ := keys1_spec e; obtain ⟨i, u⟩ := getElem?_of_mem m; obtain ⟨x, v, -, -, w⟩ := f i (n ▸ (List.getElem?_eq_some_iff.1 u).1)
    obtain ⟨_, _, _, d⟩ := d x v; exact Option.some.inj (u.symm.trans w) ▸ card_ak O dq off I d.1
include g sb
/-- LawS.ksi -/
theorem law_ksi {k k' : Ks} (h : Crd G U k) (h' : Crd G U k') (e : (readK cf X st).ks k = (readK cf X st).ks k') : k = k' := by
  replace e : k.map AK.key = k'.map AK.key := e; refine ext_getElem (by simpa using congrArg length e) fun n u v => ?_
  have j := congrArg (·[n]?) e; simp only [getElem?_map, getElem?_eq_getElem u, getElem?_eq_getElem v, Option.map_some, Option.some.injEq] at j
  obtain ⟨x, m, o, c⟩ := crd_ak O dq off I h _ (getElem_mem u); obtain ⟨y, m', o', c'⟩ := crd_ak O dq off I h' _ (getElem_mem v); rw [c, c'] at j ⊢; rw [ak_key, ak_key] at j
  obtain ⟨-, q, -, -, z⟩ := key_eq g O.pre (acS sb m) (acS sb m') o o' (congrArg _ j)
  rw [akOf, akOf, z, show x.ks = y.ks from congrArg Quo.ks q, show x.c.t = y.c.t from congrArg Quo.t q, show x.vr _ = y.vr _ from congrArg Key.vr j, j]
/-- LawG, for hash signers -/
theorem law_G (eo : cf.d.eo = false) (par : ∀ b, ∃ B ∈ cf.tb.rows, parOf cf b = B.par) (sp : (planF cf X st F Y).Sub a) {k p} (h : Crd G U k) (u : U.plan k p) : ∃ y, ((readK cf X st).ks k)[p.act.acct]? = some y ∧ y.t ≤ need k p ∧
    ∀ e hs sg pf rd d x, good cf ((linkK cf X st).ora e hs sg pf) k p rd d x = true → place d < (quoK (specK off) G Y y).ks.length ∧ ∃ vk m, (vk, m) ∈ sg ∧ At (quoK (specK off) G Y y) y (place d) vk ∧ OnceLinks.Msg (setup cf X) a y m (p.txid cf) := by
  obtain ⟨_, hs, s, ⟨c, mc, rfl⟩, ⟨q, mq, rfl⟩, _, _, _, _, _, _, _, bd⟩ := u; have A := sp.of_join (mem_flatMap.2 ⟨_, I.st s, mem_flatMap.2 ⟨c, Option.mem_toList.2 mc, mem_map_of_mem mq⟩⟩)
  generalize c.k = k at *; generalize q.plan = p at *; have ea := built_act bd; obtain ⟨b, eb, -⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 (Option.filter_eq_some_iff.1 bd).1).1; rw [← ea] at eb
  obtain ⟨z, m, o, rfl⟩ := crd_ak O dq off I h b (mem_of_getElem? eb); replace A := A.of_join (mem_map_of_mem (Option.mem_toList.2 eb))
  refine ⟨_, by change (map AK.key k)[_]? = _; rw [getElem?_map, eb, Option.map_some, ak_key], by rw [need, eb]; exact Nat.le_max_right .., fun e hs sg pf rd d x gd => ?_⟩; rw [quo_ac O g sb m o]
  have ov : (∀ u v w, ((linkK cf X st).ora e hs sg pf).ver u v w = sg.contains (u, v)) ∧ ((linkK cf X st).ora e hs sg pf).lok = sg.contains := by change (∀ u v w, (oraK ..).ver u v w = _) ∧ (oraK ..).lok = _; unfold oraK; cases Eg.lie e <;> exact ⟨fun _ _ _ => rfl, rfl⟩
  obtain ⟨_, eb', tx, g1, -, g2⟩ := good_sound gd; cases eb.symm.trans eb'; simp only [good, eb, Option.any_some, Bool.and_eq_true, beq_iff_eq, all_eq_true] at gd; obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, ne⟩, zk⟩, sg'⟩, -⟩, -⟩, -⟩, -⟩, ls⟩, -⟩ := gd
  have t : p.txid cf = txOf cf (p.plan.map (·.q)) p.sec := by obtain ⟨_, _ | _, _⟩ := p <;> rfl
  cases es : p.sec.toList.flatMap secLeaves
  · obtain ⟨y, ey, ta⟩ : ∃ y ∈ p.plan, y.q.tau = none := by revert ne; rw [es]; cases p.plan <;> simp [Option.filter]
    obtain ⟨-, v, mv, r⟩ := g1 y ey ta; rw [ver, eo, ite_eq_right nofun, ov.1] at r; rw [t]; rw [Option.mem_def.1 ey] at sg' A ⊢; obtain ⟨_, sg'⟩ := Option.isSome_iff_exists.1 sg'
    refine ⟨(List.getElem?_eq_some_iff.1 mv).1, _, _, contains_iff_mem.1 r, .inl ⟨v, mv, rfl⟩, .inl ?_⟩; simp only [Option.map_some, txOf]; obtain ⟨B, mb, e⟩ := par y.q.hd.branch; obtain ⟨T, mt, e'⟩ := O.row B mb; rw [e, e'] at sg' ⊢
    have dc : Safe.devC (F.N T).sc _ y.q ⊆ a.D := fun _ u => A.D (mem_append_left _ (mem_flatMap.2 ⟨T, mt, u⟩)); have cx : Safe.Cx _ _ a.D := ⟨g.nc, O.pre.num, (O.ok.par _ O.b0).1⟩
    have rn := cx.ran ⟨g.nc, O.pre.num, F.ok T⟩ sg' dc
    exact ⟨⟨_, rn.1.choose_spec.msg ta, by simp only [SReq.msg, msgOf, ChainCircuits.u, Safe.upP, X.b0.on]; rfl⟩, fun _ _ r t e => ran_one cx (F.ok T) sg' rn r ta t e⟩
  · rename_i i _; have mi : i ∈ p.sec.toList.flatMap secLeaves := es ▸ .head _; have pl : d.c.place < z.zk.length := of_decide_eq_true (zk i mi); have nz := ne_nil_of_length_pos (Nat.zero_lt_of_lt pl)
    obtain ⟨v, mv, ev⟩ := mem_map.1 (ls ▸ mem_map_of_mem (mem_map_of_mem mi)); obtain ⟨-, w, mw, n, en, -, lk⟩ := g2 v mv; rw [ov.2, ev] at lk; rw [ev, tx] at en; rw [t]
    have kz : z.tx ∈ (z.key (setup cf X)).z := ite_eq_right nz; rw [Option.mem_def.1 mw, Option.toList_some, flatMap_singleton] at mi
    refine ⟨((o.z nz).1.trans o.n.symm) ▸ pl, _, _, contains_iff_mem.1 lk, .inr ⟨_, kz, _, getElem?_eq_getElem pl, by rw [akOf, getD_eq_getElem?_getD, getElem?_eq_getElem pl]; rfl⟩, .inr ?_⟩
    refine msgL_of O.ok.lane.2.2.1 (fun _ u => A.B (mem_flatMap.2 ⟨w, Option.mem_toList.2 mw, u⟩)) (mem_map_of_mem mi) ?_ kz ?_
    · rw [Option.map_map]; exact en
    · exact lam_of (mem_eraseDups.1 mi)
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.law_ksi
#print axioms WalletNet.PlanLaws.law_G
#print axioms WalletNet.PlanLaws.planF_wf
