import WalletProgram.PlanSourceLaws
import WalletProgram.AdapterStepLemmas
/-! LawF, LawZ, LawY (but name) on linkK. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe List
variable {cf : Conf} {X : Xt} {st : Bool}
def lawF (cf st) : ConsentProgram.LawF (env cf st) := ⟨Pl.fee0 cf, (·.plan = none), fun _ _ _ _ _ => rfl, fun {l p v a} h => by
  have h : Pl.leave cf l p v a = true := h; show _ ∨ a = Pl.aim cf l p v; unfold Pl.aim; cases e : p.plan; exact .inl rfl
  simp only [Pl.leave, e, HostTiming.leaveT, Bool.and_eq_true, Option.isNone_some, Bool.false_or, beq_iff_eq] at h; exact .inr h.2.1.1⟩
theorem body_len (P) (b : Body W) : ((bodyC P).enc b).length = 60 + 4 * (b.till != 0).toNat + 32 * ((decide (b.coin ≠ 0)).toNat + (b.lane != .z).toNat + b.As.length + b.memo.length + 2 * b.pairs.length) := by
  have l k n : ((Codec.le k).enc n).length = k := by simp [Codec.le, Codec.map, Codec.rep, Codec.byte, Codec.length_toLE]
  have u k h n : ((uk k h).enc n).length = k := l ..
  have v n : (Codec.u64.enc n).length = 8 := l ..
  have w x : (w4.enc x).length = 32 := by simp only [w4, Codec.map, Codec.prod, Codec.dep, length_append, v]
  have f x : (flags.enc x).length = 1 := l ..
  have o {α} [DecidableEq α] (z : α) c b x : ((ChainCircuits.opt z c b).enc x).length = (c.enc x).length * b.toNat := by cases b <;> simp [ChainCircuits.opt, ChainCircuits.const, Codec.guard]
  simp only [bodyC, ChainCircuits.hdC, Codec.list, Codec.map, Codec.prod, Codec.dep, Codec.rep, length_append, length_flatMap, l, u, v, w, f, o, map_const', sum_replicate_nat]; omega
theorem sec_vin {cc o k l x i pl co p} (h : buildPlan cf cc o k l x i pl co = some p) : ∀ s ∈ p.sec, s.vin = Lane.vE p.ents := fun s m => by
  simp only [buildPlan, Option.bind_eq_bind, Option.bind_eq_some_iff] at h; obtain ⟨a, -, _, -, h⟩ := h
  split at h <;> simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨_, -, rfl⟩ := h; cases m; rfl
  obtain ⟨b, e, h⟩ := h; simp only [ask, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e; obtain ⟨_, -, _, -, e⟩ := e; replace e := congrArg Bq.sec e
  split at h <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h <;> obtain ⟨_, -, _, -, rfl⟩ := h <;> dsimp only at m e <;> rw [← e] at m <;> split at m <;> cases m <;> rfl
/-- what a form shows, as a function of its class -/
theorem cls_one {i y ln lg n p fee an w} (b : ConsentProgram.Bt (linkK cf X st) i y ln lg n p) (r : Pl.plan p ≠ none) (v : ConsentProgram.Pv (L := linkK cf X st) p fee an w) : ∃ t s B V, (formK cf w).y.map (fun y => (y.1, y.2.1)) = some (t, an) ∧ (formK cf w).sec = s ∧
    let tl := if lg && cf.d.P.win != 0 then 0 else ((HostTiming.plan cf.d.P cf.life n 40).getD (0, 0)).1
    (t.branch = (cf.at n).P.branch ∧ cf.tb.at? t.branch = some B ∧ (DefaultFormat.all cf.tb.tab).find? (·.s.par cf.d.o == t.memo.headD .z) = some V) ∧ (t.fee = .ofNat fee ∧ t.till.toNat = tl ∧ p.till = tl ∧ t.x.toNat = B.par.x an) ∧
    (t.n.toNat = B.par.C * t.As.length ∧ t.pairs.length = t.n.toNat ∧ t.memo.length = 3 + (V.s.wide + (cf.d.cc t.branch).toNat) * t.As.length) ∧ (p.u = ((formK cf w).tx (setup cf X)).u (setup cf X) ∧ p.cap = min y.cap (4 * cf.m * p.u)) ∧
    (decide (t.coin ≠ 0) = s.any (·.ins.length != 0) ∧ (t.lane != .z) = s.isSome) ∧ (p.sec.map (·.exp) = s.map (·.exp) ∧ ∀ z ∈ s, z.exp = (if tl = 0 then TransparentLane.expExit FixedLane.cz (n + 1) else tl + 1) ∧ z.vin + toInt t.vbal = Lane.vO z.outs) ∧
    ((lg && cf.d.P.win != 0) = true → y.till ≠ 0) := by
  obtain ⟨k, _, x0, x, g, _, ch, _, _, _, a0, hx, b, rfl⟩ := b; obtain ⟨g', _, _, _, _, f, pv, is⟩ := v; have ik := is_kind (.act a0 : ConsentProgram.Is (linkK cf X st) ..)
  replace ik : x.cap = y.cap ∧ x.life = (if lg && cf.d.P.win != 0 then 0 else 40) ∧ x.last ≤ y.till + 1 := by rcases hx with rfl | ⟨_, rfl⟩ <;> exact ik.2
  obtain ⟨s1, s2, ⟨q, hq, t, v, rfl, ⟨pk, an', sc⟩, bd, hd, -, fe⟩ | ⟨n, -⟩⟩ := form_wire pv is; swap; exact absurd n r
  obtain ⟨pl, rl⟩ := Option.filter_eq_some_iff.1 pv; replace pl := (Option.filter_eq_some_iff.1 pl).2; obtain ⟨⟨_, _⟩, pk, ⟨⟩⟩ := Option.map_eq_some_iff.1 pk; obtain ⟨_, -, sg, -⟩ := prove_inv pv
  have vn := sec_vin (build_sane (cf := cf.for _ _) b).1
  obtain ⟨fm, -⟩ := build_firm (cf := cf.for _ _) b; obtain ⟨rfl, py, -, -, ak, -, ⟨-, n, -⟩ | ⟨-, bq, _, _, as, e1, -, -, -, -, _, -, e2, sh⟩⟩ := build_act (build_sane (cf := cf.for _ _) b).1; exact absurd n r
  rw [← (Option.some.inj (hq.symm.trans e2) :), hd.symm] at sh; have as := ask_spec as
  simp only [Pl.plain, relay, Bq.shows, Pl.firm, pk, Option.mem_def.1 hq, ← hd, head?_cons, Option.bind_some, Option.map_some, Option.all_some, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, any_eq_true, St.cks, all_cons, py, Nat.add_sub_cancel, Option.all_eq_true] at pl rl sh fm
  obtain ⟨⟨⟨u1, u2⟩, u3, u4⟩, V, u5, u6⟩ := pl; obtain ⟨⟨-, B, r1, ⟨⟨-, Z, -, r2⟩, -, r3⟩, r4, -⟩, -⟩ := rl
  have tl : ((Pl.act p).span cf ch.length).1 = if lg && cf.d.P.win != 0 then 0 else ((HostTiming.plan cf.d.P cf.life ch.length 40).getD (0, 0)).1 := by rw [Act.span, ik.2.1]; split <;> rfl
  have fy : (formK cf (.inl v)).y = some (t, an, f.anc) := by show Option.map _ (bodyOf cf.d v) = _; erw [bd]; exact congrArg (fun z => some (t, z)) an'
  have fs : (formK cf (.inl v)).sec = f.sec := sc; obtain ⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, ⟨⟨-, h4⟩, -⟩, h5⟩, -⟩, -, h6⟩ := sh; rw [as.2.2.2.1, ← e1] at h2; rw [← e1] at h4 h6; rw [as.2.2.2.2.1] at h5; erw [tl] at h5 u3 u4
  refine ⟨t, f.sec, B, V, by rw [fy]; rfl, fs, ⟨h1, r1, u5⟩, ⟨fe, by rw [← u3, Pl.till, hq]; exact congrArg (·.till.toNat) hd, u3, r3⟩, ⟨by have := (Bool.and_eq_true_iff.1 r2).1; split at this <;> exact beq_iff_eq.1 this, r4.1.1.2, u6⟩,
    ⟨by rw [u1]; simp only [OnceLinks.Tx.u, OnceLinks.Form.tx, fy, fs, Option.map_some, Option.map_map, Option.getD_some, body_len]; rfl, ik.1 ▸ u2⟩, ?_⟩
  rw [← and_assoc]; refine ⟨?_, fun e z => by rw [if_pos e, if_pos rfl] at h5; have := ik.2.2; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_zero] at h5; omega⟩
  cases e : Pl.sec p <;> simp only [e, Option.mapM_none, Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_none, Option.map_some, Option.getD] at sg h2 h4 <;> replace h4 := (Option.ite_none_right_eq_some.1 h4).1 <;> simp only [Bool.and_eq_true, beq_iff_eq] at h4
  · rw [← sg]; simp [h2, h4.1.2]
  · obtain ⟨z, u, sg⟩ := sg; rw [← sg]; have w := signed_spec u; have l := congrArg length w.2.1; simp only [length_map] at l
    refine ⟨⟨?_, by simpa [h2] using (fm.1.1 _ e).1.2⟩, congrArg some w.2.2.2.1.symm, fun _ m => ?_⟩
    · have := h4.2; have q := h4.1.2; rw [Option.any_some, l]; simp only [TransparentLane.reads] at this q; generalize Sec.ins _ = j at this q; cases j; simp [q]; simp at this; simp [q, Ne.symm this.1]
    · cases m; exact ⟨w.2.2.2.1 ▸ u4 _ e, by rw [h3, w.2.2.1, ← (h6 _ e).2, vn _ e]; cases (Option.filter_eq_some_iff.1 u).1; rfl⟩
theorem law_cls {i y ln lg i' y' ln' lg' n p p' fee an w fee' an' w'} (b : ConsentProgram.Bt (linkK cf X st) i y ln lg n p) (b' : ConsentProgram.Bt (linkK cf X st) i' y' ln' lg' n p') (r : Pl.plan p ≠ none) (r' : Pl.plan p' ≠ none)
    (v : ConsentProgram.Pv (L := linkK cf X st) p fee an w) (v' : ConsentProgram.Pv (L := linkK cf X st) p' fee' an' w') (e : HushGames.nums (N := netW cf X) y ln lg (formK cf w) = HushGames.nums (N := netW cf X) y' ln' lg' (formK cf w')) :
    ConsentProgram.nxt (lawF cf st) p = ConsentProgram.nxt (lawF cf st) p' ∧ (fee = fee' → an = an' → (formK cf w).shape (setup cf X) = (formK cf w').shape (setup cf X)) := by
  obtain ⟨t, s, B, V, a1, a2, ⟨a3, a4, a5⟩, ⟨a6, a7, a8, a9⟩, ⟨c1, c2, c3⟩, ⟨c4, c5⟩, ⟨c6, c7⟩, ⟨c8, c9⟩, c0⟩ := cls_one b r v
  obtain ⟨t', s', B', V', b1, b2, ⟨b3, b4, b5⟩, ⟨b6, b7, b8, b9⟩, ⟨d1, d2, d3⟩, ⟨d4, d5⟩, ⟨d6, d7⟩, ⟨d8, d9⟩, d0⟩ := cls_one b' r' v'
  generalize formK cf w = f at *; generalize formK cf w' = f' at *; rw [Option.map_eq_some_iff] at a1 b1; obtain ⟨⟨t, an, _⟩, a1, ⟨⟩⟩ := a1; obtain ⟨⟨t', an', _⟩, b1, ⟨⟩⟩ := b1; dsimp only at *
  simp only [HushGames.nums, OnceLinks.Form.count, a1, b1, a2, b2, ← c4, ← d4, Option.toList_some, flatMap_singleton, cons_append, nil_append, map_cons, cons.injEq, Int.ofNat_eq_natCast, Int.natCast_inj] at e; obtain ⟨-, -, e1, e2, e3, e4, e5⟩ := e
  have br := a3.trans b3.symm; cases (br ▸ a4).symm.trans b4; cases (W4.toNat_inj e4 ▸ a5).symm.trans b5
  have l : (lg && cf.d.P.win != 0) = (lg' && cf.d.P.win != 0) := by cases lg <;> cases lg' <;> cases h : cf.d.P.win != 0 <;> simp_all
  rw [l] at a7 a8 c9; have tl := UInt64.toNat_inj.1 (a7.trans b7.symm); have ml : t.memo.length = t'.memo.length := by rw [c3, d3, br, e3]
  have sz : s.map (fun z => (z.ins.length, z.outs.length, (secC.enc z).length, z.exp)) = s'.map fun z => (z.ins.length, z.outs.length, (secC.enc z).length, z.exp) := by
    cases s <;> cases s' <;> simp [Int.natCast_inj] at e5 ⊢; exact ⟨e5.1, e5.2.1, e5.2.2, (c9 _ rfl).1.trans (d9 _ rfl).1.symm⟩
  have u : Pl.u p = Pl.u p' := by
    rw [c4, d4]; simp only [OnceLinks.Tx.u, OnceLinks.Form.tx, a1, b1, a2, b2, Option.map_some, Option.map_map, Option.getD_some, body_len, c6, c7, d6, d7, c2, d2, c1, d1, ml, e3, tl]; cases s <;> cases s' <;> simp at sz ⊢; simp [sz]
  have x : (Pl.sec p).map (·.exp) = (Pl.sec p').map (·.exp) := by rw [c8, d8]; simpa [Function.comp_def] using congrArg (Option.map (·.2.2.2)) sz
  refine ⟨?_, fun g h => ?_⟩
  · have cp := c5.trans (e2.trans d5.symm); have tp := a8.trans b8.symm; have la : Pl.last cf p = Pl.last cf p' := funext fun _ => by
      unfold Pl.last; rw [tp]; revert r r' x; cases Pl.plan p <;> cases Pl.plan p' <;> cases Pl.sec p <;> cases Pl.sec p' <;> simp +contextual
    obtain ⟨_, r⟩ := Option.ne_none_iff_exists'.1 r; obtain ⟨_, r'⟩ := Option.ne_none_iff_exists'.1 r'
    funext _ _; simp only [ConsentProgram.nxt, lawF, Pl.aim, Pl.fee0, Pl.retry, Pl.redo, r, r', cp, tp, u, la, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false]
  · subst g h; simp only [OnceLinks.Form.shape, OnceLinks.Form.fee, OnceLinks.Form.tx, OnceLinks.Tx.pub, a1, b1, a2, b2, a6, b6, a9, b9, c1, d1, ml, e3, tl, br, Option.map_some, Option.getD_some, Option.toList_some, flatMap_singleton]
    cases s <;> cases s' <;> simp at sz ⊢; simp [sz, (c9 _ rfl).2, (d9 _ rfl).2]
theorem law_pub {p fee an w} (r : Pl.plan p = none) (v : ConsentProgram.Pv (L := linkK cf X st) p fee an w) : ((formK cf w).tx (setup cf X)).pub = 0 := by
  obtain ⟨_, _, _, _, _, _, pv, is⟩ := v; obtain ⟨-, -, ⟨_, m, -⟩ | ⟨-, _, _, rfl, -⟩⟩ := form_wire pv is; cases r.symm.trans m; rfl
theorem lawZ (f : Fit cf X) : ConsentProgram.LawZ (linkK cf X st) (lawF cf st) :=
  ⟨fun _ => rfl, fun h => have := (law_is (.act h : ConsentProgram.Is (linkK cf X st) ..)).1; ⟨this, fun _ => this⟩, fun r b => (kind_plan b).2 (by
    obtain ⟨u, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 r; exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 u).2), fun ⟨_, _, _, _, _, _, a, b⟩ => law_proved f a b, law_cls⟩
theorem law_units (g c b) (h : g.born ≤ c.length) : ((readK cf X st).blk g c b).units = ((readK cf X st).blk ⟨none, 0, 0, 0⟩ c b).units := by
  rw [blk_eq, blk_eq]; dsimp only; rw [if_neg (by simp; omega), if_neg (by simp)]; rfl
variable {F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs} {sp} (t : FitH cf X F sp) (t' : FitP cf X F sp) {U : Univ (linkK cf X st).prog} {Y} (i : U.In Y) {a : OnceLinks.Cs}
  (s1 : (heldC cf X st F sp Y).Sub a) (s2 : (planC cf X st F sp Y).Sub a) (gd : OnceLinks.Good (setup cf X) a)
include t i s1 gd in
theorem law_late {g k c} (h : U.host g k) (u : U.ch c) (B : ConsentProgram.Born (readK cf X st) g k c) (n : (viewOf (S := ((linkK cf X st).env g).sys) k (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k c)).held ≠ []) : g.born ≤ c.length := by
  obtain ⟨e, q⟩ := exists_mem_of_ne_nil _ n; obtain _ | ⟨_, c⟩ := c; (cases st <;> cases q); have H := has (g := g) t i s1 gd h u; rw [HostCore.View.held, kept_box t gd H] at q
  obtain ⟨_, y, x, p, -, m⟩ := (vtie t gd.ncL H).box (mem_filter.1 q).1; have p := mem_of_getElem? p; have z := born_to B y p
  obtain ⟨d, md, rfl⟩ := mem_map.1 p; have T := OnceLinks.tie t.lane.num.2 H.led (H.kc d md); obtain ⟨v, w, m⟩ := mem_fnd.1 m
  exact Nat.le_of_not_lt fun l => nomatch ((T.md v w).symm.trans (z v w (Nat.lt_trans (mem_evs.1 w).1.length_le l))).sub' (mem_map_of_mem m)
include t' i s2 gd in
theorem law_sameY {k k' p p'} (h : U.plan k p) (h' : U.plan k' p') (e : Pl.txid cf p = Pl.txid cf p') : (Pl.plan p = none ↔ Pl.plan p' = none) ∧ (Pl.ins cf p).Perm (Pl.ins cf p') ∧ Pl.till p = Pl.till p' ∧ Pl.lives cf p = Pl.lives cf p' := by
  refine and_left_comm.1 ⟨(law_same t' i s2 gd h h' e).1, ?_⟩; obtain ⟨u, v⟩ := plan_same t' i s2 gd h h' e; rw [funext_iff]
  obtain ⟨_, _ | _, _, _ | _, _⟩ := p <;> obtain ⟨_, _ | _, _, _ | _, _⟩ := p' <;> simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at u v <;> simp [Pl.till, Pl.lives, Pl.hi, u, v]
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.lawZ
