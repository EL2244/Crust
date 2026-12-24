import WalletProgram.PlanOnceLaw
import WalletProgram.DeviceLinkLaw
import WalletProgram.PoolAdmission
/-! LawQ src, most, own and LawPk lab, spent on linkK. -/
variable [WalletNet.Prims]
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe
theorem bind2 {S : Setup} {F a c c' k k' x x'} (dn : S.c.dn = W4.ofNat) (L : Led S F a c) (L' : Led S F a c') (kc : (heldCs S F k c).Sub a) (k2 : (heldCs S F k' c').Sub a) (m : x ∈ fn S k c) (m' : x' ∈ fn S k' c')
    (h : x.1.id = x'.1.id) {t} (n : Tag S.o a.D t x.1.id) : k.au = k'.au := by
  obtain ⟨d, p, y, q, rfl⟩ := (fnd_cases m).resolve_right fun ⟨_, _, q, _, u⟩ => (L.tag _ (coin_in u)).2 _ (q ▸ n); obtain ⟨d', p', y', q', rfl⟩ := (fnd_cases m').resolve_right fun ⟨_, _, q, _, u⟩ => (L'.tag _ (coin_in u)).2 _ (q ▸ h ▸ n)
  obtain ⟨p, q, -⟩ := raw_ok dn L kc p (nt_raw q); obtain ⟨p', q', -⟩ := raw_ok dn L' k2 p' (nt_raw q'); simp only [HN.calls, openC, keyC, append_subset, cons_subset] at q q'; have n := @NC.args _ _ _ _ L.cx.nc
  have e4 := (n q.1.1.2.1 q'.1.1.2.1 (L.cx.cm q.1.1.1 q'.1.1.1 h).1).2; simp only [cons.injEq, and_true] at e4
  have e5 := p.symm.trans (e4.2.trans p'); simp only [PK.pk, LedgerRules.ChainCircuits.u, L.cx.ok.on] at e5; have e5 := (n q.1.1.2.2.1 q'.1.1.2.2.1 e5).2; simp only [cons.injEq, and_true] at e5
  exact (cons.inj (n q.1.2.1 q'.1.2.1 e5.1).2).1
theorem law_lab {S : Setup} {P : Prog (net S)} {V : DSpec P} {F G Y a} {U : Univ P} (O : DOk F) (I : U.In Y) (g : Good S a) (sb : (callsK V F G Y).Sub a) {p p' q q' l l' v t t' n n' y y'}
    (h : Drew U G p q (.enrol l v t n) y) (h' : Drew U G p' q' (.enrol l' v t' n') y') : l = l' := by
  obtain ⟨x, m, o, -, -, e⟩ := card_ac (V := V) O I h.1 (.inr rfl); obtain ⟨x', m', o', -, -, e'⟩ := card_ac (V := V) O I h'.1 (.inr rfl); have e := e _ _ _ _ rfl; have e' := e' _ _ _ _ rfl
  exact e.2.1.trans ((key_eq g O.pre (acS sb m) (acS sb m') o o' (e.2.2.1.symm.trans e'.2.2.1)).2.2.2.1.trans e'.2.1.symm)
end LedgerRules.HushGames.OnceLinks
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe List
variable {cf : Conf} {X : Xt} {st : Bool}
theorem law_src {g a k ch x ins pl co p} (b : ((linkK cf X st).fn g).build a k ch x ins pl co = some p) : (Pl.act p).acct = Act.acct x := congrArg Act.acct (built_act b)
theorem is_kind {k i y ln lg v x} (h : ConsentProgram.Is (linkK cf X st) k i y ln lg v x) : (x.kind = .lane → ln = true) ∧ x.cap = y.cap ∧ x.life = (if lg && cf.d.P.win != 0 then 0 else 40) ∧ x.last ≤ y.till + 1 := by
  obtain ⟨x0, m0, _, _, _, rfl⟩ := is_act h; have m0 := Option.mem_def.1 m0; simp only [actK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at m0; obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := m0
  refine ⟨by cases ln; simp only [Bool.false_eq_true, ite_false]; split <;> nofun; simp, rfl, rfl, ?_⟩; dsimp only; split; omega; exact Nat.le_trans (length_filter_le ..) (by simp)
theorem kind_plan {g a k ch x ins pl co p} (b : ((linkK cf X st).fn g).build a k ch x ins pl co = some p) : Pl.plan p = none ↔ Act.kind x = .lane := by
  obtain ⟨-, -, -, -, _, -, ⟨u, e, -⟩ | ⟨u, _, _, _, -, -, -, -, -, -, _, -, e, -⟩⟩ := build_act (build_sane (cf := cf.for _ _) b).1 <;> simp [u, e]
theorem law_most {g a k ch x ins pl co p} (b : ((linkK cf X st).fn g).build a k ch x ins pl co = some p) : (Pl.ins cf p).length ≤ 64 := by
  rw [(law_ins b).1.length_eq, length_map]; have h := (build_sane (cf := cf.for _ _) b).1
  simp only [buildPlan, Option.bind_eq_bind, Option.bind_eq_some_iff] at h; obtain ⟨_, -, _, g, -⟩ := h; have g := gd g; simp only [Bool.and_eq_true, decide_eq_true_eq] at g; exact g.2.1.1.1
variable {F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs} {sp} (t : FitH cf X F sp) (t' : FitP cf X F sp) {U : Univ (linkK cf X st).prog} {Y} (i : U.In Y) {a : OnceLinks.Cs}
  (s1 : (heldC cf X st F sp Y).Sub a) (s2 : (planC cf X st F sp Y).Sub a) (gd : OnceLinks.Good (setup cf X) a)
include t t' i s1 s2 gd
theorem law_ownQ {k j y lg v x g o ch ins pl co p k' j' y' ln' lg' v' x' g' o' ch' ins' pl' co' p'} (is : ConsentProgram.Is (linkK cf X st) k j y false lg v x) (b : ((linkK cf X st).fn g).build o k ch x ins pl co = some p) (h : U.plan k p)
    (f : ConsentProgram.FndA (linkK cf X st) (readK cf X st) U k p) (is' : ConsentProgram.Is (linkK cf X st) k' j' y' ln' lg' v' x') (b' : ((linkK cf X st).fn g').build o' k' ch' x' ins' pl' co' = some p') (h' : U.plan k' p')
    (f' : ConsentProgram.FndA (linkK cf X st) (readK cf X st) U k' p') (e : Pl.txid cf p = Pl.txid cf p') : y.src = y'.src := by
  have K := clean t' s2 gd; obtain ⟨-, z, u, _, _, ku, H, f⟩ := fnd_ins t t' i s1 s2 gd f; obtain ⟨-, -, u', _, _, ku', H', f'⟩ := fnd_ins t t' i s1 s2 gd f'; obtain ⟨n, m⟩ := exists_mem_of_ne_nil _ z
  obtain ⟨w, w1, rfl⟩ := f n m; obtain ⟨w', w2, w3⟩ := f' _ ((law_same t' i s2 gd h h' e).1.subset m); rw [built_act b] at ku; rw [built_act b'] at ku'
  obtain ⟨x0, m0, _, _, _, rfl⟩ := is_act is; obtain ⟨x1, m1, _, _, _, rfl⟩ := is_act is'; rw [← (act_spec K.mono m0).1 u ku, ← (act_spec K.mono m1).1 u' ku']
  rcases ins_cases K m with ⟨q, hq, r⟩ | ⟨s, hs, _, r, -⟩
  · obtain ⟨n, r, e⟩ := mem_map.1 r; obtain ⟨⟨_, _⟩, c1, c2⟩ := ((firm t' i s2 gd h).pool q hq).2.2.2.2 n r
    exact OnceLinks.bind2 t.lane.num.2 H.led H'.led (H.kc _ (mem_of_getElem? ku)) (H'.kc _ (mem_of_getElem? ku')) w1 w2 w3.symm ⟨_, c1, (c2.trans e).symm⟩
  · have m0 := Option.mem_def.1 m0; simp only [actK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at m0; obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := m0
    obtain ⟨-, -, -, -, _, -, ⟨u, -⟩ | ⟨-, _, _, _, -, e1, -, -, -, -, _, -, -, sh⟩⟩ := build_act (build_sane (cf := cf.for _ _) b).1; (simp only [Bool.false_eq_true, ite_false] at u; split at u <;> cases u)
    simp only [Bq.shows, Bool.and_eq_true, Option.all_eq_true, beq_iff_eq, Bool.false_eq_true, ite_false] at sh; have := (sh.2.2 s (e1 ▸ hs)).1.1
    rw [ids, List.isEmpty_iff.1 (this.trans (by split <;> rfl))] at r; cases r
omit s1 in
theorem spent_core {k b0 c p d w} (L : OnceLinks.Led _ F a (b0 :: c)) (kc : (OnceLinks.heldCs _ F d (b0 :: c)).Sub a) (u : U.ch (b0 :: c)) (pl : U.plan k p) (m : Pl.txid cf p ∈ mined (N := netW cf X) (b0 :: c))
    (w2 : w ∈ OnceLinks.fn (setup cf X) d (b0 :: c)) (w3 : ∀ e ∈ evs (N := netW cf X) (b0 :: c), OnceLinks.hX (setup cf X) e w.2 = false) : w.1.id ∉ Pl.ins cf p := fun n => by
  have K := clean t' s2 gd; have fm := firm t' i s2 gd pl
  obtain ⟨b, r, sf, -, m2⟩ := mined_has t' i s2 gd u m; obtain ⟨G, lk, _, _, Gr, -, gd'⟩ := gr t' i s2 gd u
  have mg : (resK cf X r b, (cutG b.2.2).1) ∈ gOf cf X (b0 :: c) := by obtain ⟨w, e⟩ := sf; obtain ⟨_, q⟩ := gOf_app (cf := cf) (X := X) (c := b :: r) w; rw [← e, q]; exact mem_append_right _ mem_cons_self
  obtain ⟨i1, i2⟩ := in_chain K Gr mg fm m2; have ro {e y} p q := OnceLinks.raw_ok (e := e) (y := y) t.lane.num.2 L kc p (OnceLinks.nt_raw q)
  rcases ins_cases K n with ⟨y, hy, n⟩ | ⟨s, hs, j, n, ej⟩
  · obtain ⟨nt, n1, n2⟩ := mem_map.1 n; obtain ⟨⟨_, _⟩, c1, c2⟩ := (fm.pool y hy).2.2.2.2 nt n1
    obtain ⟨_, p1, x, p2, rfl⟩ := (OnceLinks.fnd_cases w2).resolve_right fun ⟨_, _, q, _, u⟩ => (L.tag _ (OnceLinks.coin_in u)).2 _ ⟨_, c1, q.symm.trans (c2.trans n2).symm⟩
    obtain ⟨z, mz, -, rt⟩ := i1 y hy; obtain ⟨k1, k2, k3, -⟩ := ro p1 p2; obtain ⟨_, O⟩ := Gr.ok; obtain ⟨_, _, O⟩ := O _ (suffix_refl _); have bo := (O.body z mz).1
    rcases mem_append.1 (rt _ n) with r | r; swap
    · have r : _ ∈ z.us cf.d.o := r; have hd := bo.hd; unfold WB.us Hd.u at r; unfold Safe.hdC at hd; split at r; cases r; rename_i n0; rw [if_neg n0] at hd
      cases K.cx.tag k3 ⟨_, hd (mem_append_right _ (.head _)), mem_singleton.1 r⟩
    obtain ⟨ap, ma, ea⟩ := mem_map.1 r; rw [show (setup cf X).b0.par = P0 cf from t.fit.b0] at k1
    obtain ⟨dd, md, -, e⟩ := O.spent_shows K.cx (append_subset.1 (append_subset.1 k2).1).1 k1 mz ma ea; rw [O.acts] at md; obtain ⟨z', my, md⟩ := mem_flatMap.1 md; obtain ⟨pr, mi, rfl⟩ := mem_map.1 md
    obtain ⟨bb, v1, v2⟩ := mem_flatMap.1 (OnceLinks.bodies_mem (t := z'.b) t.tie gd' (by rw [← (gOf_eq _).1, ← Fam.mkZ_b (F := G) (lk := lk)]; exact mem_map_of_mem my)); obtain ⟨rr, v3⟩ := split_mem v1
    obtain ⟨tx, x1, x2⟩ := ((L.blk v3).2.1 _).1 v2
    exact Bool.eq_false_iff.1 (w3 (rr, bb, tx) (mem_evs.2 ⟨v3, x1⟩)) ((Option.any_eq_true ..).2 ⟨_, x2, any_eq_true.2 ⟨pr, mi, by rw [beq_iff_eq, ← UInt64.ofNat_toNat (x := z'.b.x), OnceLinks.mkG, show (setup cf X).b0.par = P0 cf from t.fit.b0]; exact e⟩⟩)
  · obtain ⟨z, z1, z2, -⟩ := i2 s hs
    obtain ⟨ev, e1, -, e3⟩ := L.sec z (by rw [(gOf_eq _).2.2] at z1; show z ∈ flatMap _ (lblks _ X.b0.par _ _); rw [t.fit.b0]; exact z1); have ji : j ∈ ev.2.2.ins := e3 ▸ (z2 ▸ n : j ∈ ids _); have jc := L.tag _ (L.src ev e1 ji)
    obtain ⟨j', q0, q1, -, q2⟩ := (OnceLinks.fnd_cases w2).resolve_left fun ⟨_, p1, _, p2, e⟩ => jc.2 _ (by subst e; exact (show Note.cm _ _ = _ from ej) ▸ (ro p1 p2).2.2.1)
    obtain rfl : j = j' := by rw [← jc.1, ← ej, q1, (L.tag _ (OnceLinks.coin_in q2)).1]
    have := w3 ev e1; rw [q0] at this; exact Bool.eq_false_iff.1 this (contains_iff_mem.2 ji)
theorem law_spent {g k c p} (h : U.host g k) (u : U.ch c) (B : ConsentProgram.Born (readK cf X st) g k c) (pl : U.plan k p) (m : Pl.txid cf p ∈ mined (N := netW cf X) c) :
    ∀ e ∈ (viewOf (S := ((linkK cf X st).env g).sys) k (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k c)).held, Nt.id cf.d e.x ∉ Pl.ins cf p := fun e q n => by
  obtain _ | ⟨b0, c⟩ := c; cases m
  have H := has (g := g) t i s1 gd h u; rw [HostCore.View.held, kept_box t gd H] at q
  obtain ⟨_, _, w, w0, ⟨d, dn, -, w1, -⟩, w2, w3⟩ := (vtie t gd.ncL H).held1 B q; rw [getElem?_map, dn] at w0; cases w0; rw [← w1] at n
  exact spent_core t t' i s2 gd H.led (H.kc _ (mem_of_getElem? dn)) u pl m w2 w3 n
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.law_ownQ
#print axioms WalletNet.PlanLaws.law_spent
#print axioms LedgerRules.HushGames.OnceLinks.law_lab
