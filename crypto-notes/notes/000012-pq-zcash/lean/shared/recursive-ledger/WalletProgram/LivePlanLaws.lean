import WalletProgram.PlanSourceLaws
/-! LIVE's plan laws on linkK: till, spent (any listed key), long, tag. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe List
variable {cf : Conf} {X : Xt} {st : Bool}
theorem x1_of {o : Ops W} {P Au low ks x q z ln p} (h : ChainCircuits.build o P Au low (fun _ => true) ks x q z [] ln = some p) : p.dr.x1 = bX1 P x q.ext.till ∧ x + P.win.toNat + 1 < 2 ^ 64 := by
  obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨e, b, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨u, c, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [draft_eq] at b; obtain ⟨w, b⟩ := Option.ite_none_right_eq_some.1 b; obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 b; simp only [bGuard, Bool.and_eq_true, decide_eq_true_eq] at w
  obtain ⟨_, -, c⟩ := Option.bind_eq_some_iff.1 c; obtain ⟨_, -, c⟩ := Option.bind_eq_some_iff.1 c; cases c; exact ⟨rfl, w.1.1.1.2⟩
theorem x1_eq {cc o k l x i pl co p y} (h : buildPlan cf cc o k l x i pl co = some p) (u : p.plan = some y) : let t := (x.span cf l).1
    (t = 0 → y.dr.x1.toNat = (l - 1) / cf.d.P.E + (cf.at l).P.win.toNat ∧ (cf.at l).P.win ≠ 0) ∧ (UInt64.ofNat t ≠ 0 → y.dr.x1 = 0 - 1) ∧ (cf.d.eo = false → cf.d.sp = 0 → p.quo = none) := by
  obtain ⟨-, -, -, -, a, v, ⟨-, z, -⟩ | ⟨-, b, g, ys, e, -, qu, -, -, s, w, -, z, sh⟩⟩ := build_act h <;> cases u.symm.trans z; rw [← (ask_spec e).2.2.2.2.1, qu]
  have be : b.e = (l - 1) / cf.d.P.E ∧ (cf.d.eo = false → cf.d.sp = 0 → b.quo = none) := by
    simp only [ask, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e; obtain ⟨_, -, _, -, rfl⟩ := e; exact ⟨rfl, fun a b => by simp [whoOf, Conf.at, a, b]⟩
  suffices g.dr.x1 = bX1 (cf.at l).P b.e b.r.ext.till ∧ b.e + (cf.at l).P.win.toNat + 1 < 2 ^ 64 from ⟨fun t => by
    simp only [Bq.shows, t, Bool.and_eq_true, ite_true, bne_iff_ne] at sh; refine ⟨show g.dr.x1.toNat = _ from ?_, sh.1.1.2.2.1⟩
    rw [this.1, t, bX1, if_neg (by simpa using sh.1.1.2.2.1), ← be.1, UInt64.toNat_add, UInt64.toNat_ofNat']; omega, fun t => this.1.trans (if_pos (.inr t)), be.2⟩
  rcases s with s | ⟨-, s⟩ <;> obtain ⟨r, s1, s⟩ := Option.bind_eq_some_iff.1 s <;> obtain ⟨q, s2, s⟩ := Option.bind_eq_some_iff.1 s <;> obtain ⟨p0, s3, s⟩ := Option.bind_eq_some_iff.1 s <;>
    obtain ⟨_, -, s⟩ := Option.bind_eq_some_iff.1 s <;> obtain ⟨_, -, s⟩ := Option.bind_eq_some_iff.1 s <;> cases s <;>
    obtain ⟨_, -, s1⟩ := Option.bind_eq_some_iff.1 s1 <;> obtain ⟨_, -, ⟨⟩⟩ := Option.bind_eq_some_iff.1 s1 <;> obtain ⟨_, s4, s5⟩ := Option.bind_eq_some_iff.1 s2 <;> obtain ⟨_, -, ⟨⟩⟩ := Option.bind_eq_some_iff.1 s4 <;> cases s5 <;> exact x1_of s3
theorem law_tag {sd q co pg d y} (h : (linkK cf X st).dev sd q co = some (pg, .card d, y)) : (linkK cf X st).tags q = [] := by
  obtain ⟨_, _ | _ | _ | _ | _ | _⟩ := q <;> first | rfl | (obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 h; cases e)
variable (dq : ∀ b ∈ cf.tb.rows, b.d = cf.dq) (pk : ∀ a b, pkOf FixedLane.prim a b < 2 ^ 256) (num : ∀ i < cf.tb.cap, (cf.d.o.num (i : Nat)).toNat = i) (mono : ∀ a b, a ≤ b → cf.d.hs.exp a ≤ cf.d.hs.exp b) {U : Univ (linkK cf X st).prog}
  {G g k p o rd d u r s n y j y' ln lg v x g' a' ch ins pl co} (is : ConsentProgram.Is (linkK cf X st) k j y' ln lg v x) (b : ((linkK cf X st).fn g').build a' k ch x ins pl co = some p)
  (c : ConsentProgram.CardOk (linkK cf X st) U G g k u d) (ac : ((linkK cf X st).fn g).cdAcct d = (Pl.act p).acct) (dr : Drew U G u (g.grp, .press r (req o k p rd d)) (.pay s n) y)
section
include dq pk num mono is b c ac dr
theorem till_iff (l) : l ≤ s.till ↔ (∀ y ∈ p.plan, (p.till = 0 ∨ l ≤ p.till) ∧ l ≤ cf.d.hs.exp y.dr.x1.toNat) ∧ ∀ x ∈ p.sec, l ≤ x.exp - 1 := by
  obtain ⟨fm, sy, -⟩ := build_firm (cf := cf.for _ _) b; replace fm : p.firm cf k = true := fm; replace sy : p.says cf k = true := sy
  obtain ⟨pa, -⟩ := build_act (build_sane (cf := cf.for _ _) b).1; obtain ⟨x0, m0, _, _, _, rfl⟩ := is_act is; have a2 := (act_spec mono m0).2.1
  obtain ⟨-, sd, us, _, pg, -, dv, rd'⟩ := dr.1; obtain ⟨⟨_, sg⟩, dp, ⟨⟩⟩ := Option.map_eq_some_iff.1 dv; obtain ⟨ak, ka, -⟩ := (Option.any_eq_true ..).1 sy
  have mi : Mine cf (sdK cf X sd) d ak := by
    rcases c with ⟨R, f, rfl⟩ | ⟨⟨l, f, un⟩, q, _, _, ⟨-, sd', us', _, _, -, dv, -⟩, -⟩
    · have := (fit_spec f).1; have w := mine_fit (cf := cf.for _ _) dq (sdK cf X sd) f; cases mem_singleton.1 (this ▸ (mem_of_getElem? ka : ak ∈ keysR _ R)); exact ⟨w.1, w.2, w.3⟩
    · cases us.symm.trans us'; obtain ⟨n, f⟩ := keys1_spec f; have lt := n ▸ (List.getElem?_eq_some_iff.1 ka).1; obtain ⟨e, m, sg, lb, f⟩ := f _ lt
      cases un e m (by rw [ac]; simp only [cdAcct, sg, lb]; simp; exact num _ lt); cases f.symm.trans ka
      obtain ⟨q, _ | _ | _ | _ | _ | _⟩ := q <;> obtain ⟨_, dw, e⟩ := Option.map_eq_some_iff.1 dv <;> cases e <;>
        first | exact let w := mine_one (cf := cf.for _ _) (i := 0) dq pk sg (.inl dw); ⟨w.1, w.2, w.3⟩ | exact let w := mine_one (cf := cf.for _ _) (y := ⟨[], [], [], []⟩) dq pk sg (.inr dw); ⟨w.1, w.2, w.3⟩
  obtain ⟨_, ⟨⟩, -, -, -, -, -, t6⟩ := screen (cf := cf) ka sy fm (pa ▸ a2) mi dp rd'; exact t6 l
theorem law_tillL {l0 l} (a : ConsentProgram.Alive (E := env cf st) p l0) (w : OnceLinks.row (setup cf X) l0 = OnceLinks.row (setup cf X) l) (le : l ≤ s.till) : ConsentProgram.Alive (E := env cf st) p l := by
  have q := (till_iff dq pk num mono is b c ac dr l).1 le; have fm : p.firm cf k = true := (build_firm (cf := cf.for _ _) b).1; have a : p.lives cf l0 = true := a.2
  have hi : cf.d.hi l0 = cf.d.hi l := by rw [← row_hi (X := X), w, row_hi]
  show (p.till = 0 ∨ l ≤ p.till) ∧ p.lives cf l = true; simp only [Pl.lives, Pl.firm, Bool.and_eq_true, Option.all_eq_true, decide_eq_true_eq, bne_iff_ne, hi] at a fm ⊢
  refine ⟨?_, ⟨a.1.1, fun y m => (q.1 y m).2⟩, fun z m => by have := q.2 z m; have := (fm.1.1 z m).1.1.2; omega⟩; cases m : p.plan; swap; exact (q.1 _ m).1
  cases e : p.sec; simp [m, e] at fm; simp only [Pl.till, m, e]; exact .inr (q.2 _ e)
omit dq pk num mono is b c ac dr in variable (cf) in
/-- a long act on notes whose window reaches the act's end or 156 blocks -/
def fitK (l : Nat) (y : Pay W) (ln : Bool) : Prop := ln = false ∧ cf.d.P.win ≠ 0 ∧ min y.till (l + 156) ≤ min (cf.d.hs.exp ((l - 1) / cf.d.P.E + (cf.at l).P.win.toNat)) (TransparentLane.expExit FixedLane.cz (l + 1) - 1) + 8
theorem law_long (e : lg = true) (f : fitK cf ch.length y' ln) : min y'.till (ch.length + 4 * 39) ≤ s.till + 8 := by
  obtain ⟨rfl, w, f⟩ := f; subst e; have ik := is_kind is; have lf : x.life = 0 := by simpa [w] using ik.2.2.1
  have b0 := (build_sane (cf := cf.for _ _) b).1; have sn := (Option.filter_eq_some_iff.1 b).2; obtain ⟨q, m⟩ := Option.ne_none_iff_exists'.1 fun n => nomatch ik.1 ((kind_plan b).1 n)
  simp only [Pl.sane, Pl.plain, Pl.mock, m, Option.map_some, Option.bind_some, head?_cons, Option.all_some, Bool.and_eq_true, beq_iff_eq, Option.all_eq_true, (build_act b0).1, (build_act b0).2.1, Act.span, lf, ite_true] at sn
  exact Nat.le_trans f (Nat.add_le_add_right ((till_iff dq pk num mono is b c ac dr _).2 ⟨fun z u => ⟨.inl sn.2.2.2.1.2.1, ((x1_eq b0 u).1 (by rw [Act.span, if_pos lf])).1 ▸ Nat.min_le_left ..⟩, fun z u => sn.2.2.2.1.2.2 z u ▸ Nat.min_le_right ..⟩) _)
end
variable (cf X) in
/-- calls of listed keys on each chain -/
def honC (F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs) (ks : List OnceLinks.Key) (l : List (List OnceLinks.Blk × OnceLinks.Blk × OnceLinks.Tb)) : OnceLinks.Cs := .join (l.flatMap fun x => ks.map (OnceLinks.heldCs (setup cf X) F · (x.2.1 :: x.1)))
variable {F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs} {sp} (t : FitH cf X F sp) (t' : FitP cf X F sp) {Y} (i : U.In Y) {a : OnceLinks.Cs}
  (s1 : (heldC cf X st F sp Y).Sub a) (s2 : (planC cf X st F sp Y).Sub a) (gd : OnceLinks.Good (setup cf X) a)
include t in
theorem honC_wf (ks l) : (honC cf X F ks l).Wf (setup cf X) := .join (forall_mem_flatMap.2 fun _ _ => forall_mem_map.2 fun _ _ =>
  OnceLinks.wf_of t.tie (Tg_flat fun _ => Tg_flat fun _ => Tg_app.2 ⟨by unfold openC keyC cmC; tg, Tg_flat fun _ => (t.tie.tg 0).nf _ _⟩) nofun (Sm_flat fun _ => Sm_flat fun _ => Sm_map) rfl)
include t t' i s1 s2 gd in
theorem law_spentL {ks c z} (s3 : (honC cf X F ks Y.blk).Sub a) (h : U.host g k) (pl : U.plan k p) (u : U.ch c) (m : Pl.txid cf p ∈ mined (N := netW cf X) c) (mz : z ∈ ks) : ∀ j ∈ Pl.ins cf p, j ∉ (HushGames.credit (N := netW cf X) z 0 c).map (·.1.id) := fun j n q => by
  obtain _ | ⟨b0, c⟩ := c; cases m
  have L := (has (g := g) t i s1 gd h u).led; obtain ⟨⟨_, _, bl, -⟩, -⟩ := id u; have kc := s3.of_join (mem_flatMap.2 ⟨_, i.blk bl, mem_map_of_mem mz⟩)
  have e := congrArg (map fun i : HushGames.Item W => i.id) (box_eq (OnceLinks.clean t.lane.num.2 L kc) (OnceLinks.tie t.lane.num.2 L kc)); rw [map_map, map_map] at e; rw [credit0] at q; erw [e] at q
  obtain ⟨w, q, rfl⟩ := mem_map.1 q; obtain ⟨w2, w3⟩ := mem_filter.1 ‹w ∈ _›; exact spent_core t t' i s2 gd L kc u pl m w2 (by simpa using w3) n
include t in
/-- a plan on notes lives where it is built -/
theorem law_born (lf : cf.life = {}) (is : ConsentProgram.Is (linkK cf X st) k j y' false lg v x) (b : ((linkK cf X st).fn g').build a' k ch x ins pl co = some p) : ConsentProgram.Alive (E := env cf st) p ch.length := by
  have ik := is_kind is; have b0 := (build_sane (cf := cf.for _ _) b).1; have sn := (Option.filter_eq_some_iff.1 b).2; obtain ⟨q, m⟩ := Option.ne_none_iff_exists'.1 fun n => nomatch ik.1 ((kind_plan b).1 n)
  simp only [Pl.sane, Pl.plain, Pl.mock, m, Option.map_some, Option.bind_some, head?_cons, Option.all_some, Bool.and_eq_true, beq_iff_eq, Option.all_eq_true, (build_act b0).1, (build_act b0).2.1, Nat.add_sub_cancel] at sn
  obtain ⟨u, w⟩ := sn.2.2.2.1.2; obtain ⟨x1, x2, -⟩ := x1_eq b0 m; have hi := (built_hi t.nb b).2 q m
  have tl : (x.span (cf.for g'.grp g'.born) ch.length).1 = 0 ∨ ch.length ≤ (x.span (cf.for g'.grp g'.born) ch.length).1 := by
    rw [Act.span]; split; exact .inl rfl; rw [show (cf.for _ _).life = _ from lf]; simp [HostTiming.plan, HostTiming.baseF]; omega
  have ex n : (n + 1) * cf.d.P.E ≤ cf.d.hs.exp n ∧ 0 < cf.d.P.E := by
    have := (F.N 0).exp; have a : cf.d.hs.exp n + _ + 1 = _ * X.b0.par.E := this.2 n; have c : _ + _ < X.b0.par.E := this.1; rw [show X.b0.par.E = cf.d.P.E from (congrArg Par.E t.fit.b0 :)] at a c; simp only [Nat.add_mul] at a ⊢; omega
  generalize (x.span _ _).1 = T at *; show (p.till = 0 ∨ _ ≤ p.till) ∧ p.lives cf _ = true; simp only [Pl.lives, Pl.hi, m, hi, Bool.and_eq_true, Option.all_eq_true, Option.all_some, decide_eq_true_eq]
  refine ⟨u ▸ tl, ⟨by simp, Nat.le_trans ?_ (ex _).1⟩, fun z e => by rw [w z e]; split; rw [TransparentLane.expExit, show FixedLane.cz.P.D = 8192 from rfl]; omega; omega⟩; by_cases z : T = 0
  · rw [(x1 z).1]; have := Nat.lt_mul_div_succ (ch.length - 1) (ex 0).2; rw [Nat.mul_comm] at this; exact Nat.le_trans (by omega) (Nat.le_trans this (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_add_right ..))))
  · simp only [Pl.till, m] at u; have := q.q.hd.till.toNat_lt; rw [x2 (by rw [← u, UInt64.ofNat_toNat]; exact fun e => z (by rw [← u, e]; rfl))]
    exact Nat.le_trans (show _ ≤ 2 ^ 64 by omega) (Nat.le_mul_of_pos_right _ (ex 0).2)
include t in
/-- LawB.new -/
theorem law_new (lf : cf.life = {}) (eo : cf.d.eo = false) (s0 : cf.d.sp = 0) (cap : cf.tb.cap ≠ 0) {L : Ch ((linkK cf X st).env g).sys} {l : List (HostCore.Ent ((linkK cf X st).env g).sys)} {q} (h : U.host g k) (e : actK cf X k j y' false lg v = some x) :
    let V := viewOf (S := ((linkK cf X st).env g).sys) k L; (∀ e ∈ l, V.has (Nt.id cf.d e.x) = true) → ((linkK cf X st).env g).sys.build a' k V.chain (x, l.map (·.x), pl) co = some q → V.mined.any (some ·.1 = some (Pl.txid cf q.plan)) = false →
    V.due q = true ∧ 0 < need k q.plan ∧ (Pl.act q.plan).acct < cf.tb.cap ∧ Pl.quo q.plan = none := fun hs b1 nm => by
  obtain ⟨p, b, rfl⟩ := Option.map_eq_some_iff.1 b1; have is : ConsentProgram.Is (linkK cf X st) .. := .act e; have al := law_born t lf is b; have w := (law_ins b).1; have b0 := (build_sane (cf := cf.for _ _) b).1
  have hj j (m : j ∈ Pl.ins cf p) : (viewOf (S := ((linkK cf X st).env g).sys) k L).has j = true := by obtain ⟨_, u, rfl⟩ := mem_map.1 (w.subset m); obtain ⟨z, u', rfl⟩ := mem_map.1 u; exact hs z u'
  refine ⟨Bool.and_eq_true_iff.2 ⟨all_eq_true.2 hj, ?_⟩, Nat.le_max_left .., ?_, ?_⟩
  · simp only [HostCore.View.void, Bool.not_eq_true', Bool.or_eq_false_iff]; refine ⟨⟨⟨⟨any_eq_false.2 fun z u r => ?_, nm⟩, ?_⟩, by have := al.1; simp at this ⊢; omega⟩, by simpa using al.2⟩
    · obtain ⟨r1, r2⟩ := Bool.and_eq_true_iff.1 r; obtain ⟨f, f1, f2⟩ := any_eq_true.1 (hj _ (contains_iff_mem.1 r2)); obtain ⟨f1, f3⟩ := mem_filter.1 f1
      rw [viewOf_eq] at u f1; cases nd_inj (box_nd _) f1 u (of_decide_eq_true f2); exact of_decide_eq_true r1 (of_decide_eq_true f3)
    · rw [viewOf_eq]; dsimp only; generalize map _ L = c; induction c; rfl; assumption
  · obtain ⟨u, -, -, -, _, m, -⟩ := build_act b0; have := (List.getElem?_eq_some_iff.1 m).1; rw [← u] at this; obtain ⟨_, -, -, ⟨_, f⟩ | ⟨_, rfl⟩⟩ := h
    · exact (keys1_spec f).1 ▸ this
    · exact Nat.lt_of_lt_of_le this (Nat.pos_of_ne_zero cap)
  · obtain ⟨_, m⟩ := Option.ne_none_iff_exists'.1 fun n => nomatch (is_kind is).1 ((kind_plan b).1 n); exact (x1_eq b0 m).2.2 eo s0
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.law_new
#print axioms WalletNet.PlanLaws.law_long
#print axioms WalletNet.PlanLaws.law_spentL
