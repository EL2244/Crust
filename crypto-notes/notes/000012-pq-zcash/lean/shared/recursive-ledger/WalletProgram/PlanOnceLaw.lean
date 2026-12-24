import WalletProgram.HeldSentThin
import WalletProgram.PlanLaw
import WalletProgram.PlanLawsNoClash
import WalletProgram.OnceLaws
/-! LawO (ONCE) on linkK. -/
variable [WalletNet.Prims]
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe LedgerRules.Safe.Fam LedgerRules.Safe.StandaloneCircuits _root_.Lane
/-- a mined bundle that a device read as spending a note of K carries K's quorum -/
theorem plan_auth {o : Ops W4} {P Hs} {F : Fam o P Hs} {ch D D2 d} {V : Nat → W4 × W4 → Prop} (w : WitClean F (SgT o P ch D fun t => SgQ o d 1 (V t) D) ch D D2) {K : PK W4} {p : Quo W4} {n au q ks l r y}
    (dv : Dev o P D au q ks) (mn : n ∈ q.acts true) (pk : n.pk = K.pk o P) (a : p.au o d = K.au) (k1 : keyC o K ⊆ D) (k2 : polQ o d 1 p ⊆ D) (sf : l :: r <:+ ch) (my : y ∈ l.1.flatten) (e : q.hd.m o P = y.1.m o P) :
    ∃ m, (Safe.Met p fun k => V r.length (k, m)) ∧ (∃ z ∈ D, o.H z.1 z.2 = m) ∧ ∀ au q, Ran o P D (au, q) → q.tau = none → q.msg o P = m → au = K.au ∧ q.hd = y.1.toHd := by
  have nd := (spend_of (J := 0) w).1; obtain ⟨nc, c, Z, eb, H, _⟩ := w; obtain ⟨z, mz, ez⟩ := mem_map.1 (eb ▸ inb sf my); have h := (H.body z mz).1
  obtain ⟨t, s, rfl⟩ := mem_map.1 (((cx c z.t).shown h ((cx c z.t).dev c dv) (c.hd dv.hd.1 (mC_sub h.hd) dv.hd.2 h.short (ez ▸ e))).inz.subset mn)
  have h' : (F.split _ nc).B (fun y => (∃ z ∈ D, o.H z.1 z.2 = y.2) ∧ AtTx o P ch (z.b.m o P) fun t => SgQ o d 1 (V t) D y) D z := { h with
    s := fun k l => by
      obtain ⟨a, b, m, lo, hi, p, q, r⟩ := h.s k l
      refine ⟨a, b, ⟨_, p, by rw [q]; simp only [msgOf, _root_.LedgerRules.ChainCircuits.u, c.ok.on]; rfl⟩, ?_⟩
      simp only [SWit.msg, msgOf, _root_.LedgerRules.ChainCircuits.u, c.ok.on, (cx c z.t).ok.on] at q
      exact (show m = z.b.m o P from (cons.inj (c.nc.args (b (.tail _ (.tail _ (.head _)))) p q).2).1.symm) ▸ r }
  obtain ⟨_, _, lo, hi, _, s, g⟩ := Fam.authority (K := K) c h' s k1 pk
  rw [ez] at s g; exact ⟨_, pin nd sf my s.2 p k2 a, s.1, fun _ _ v t e => have ⟨_, v⟩ := v.1; have u := g _ _ _ v t e; ⟨by simpa only [t, Option.getD_none] using u.1, u.2.1⟩⟩
variable {S : Setup} {F : Fam S.o S.b0.par S.Hs} {a : Cs} {c c' : List Blk} {k k' : Key} (L : Led S F a c) (L' : Led S F a c')
abbrev fn (S : Setup) (k : Key) (c : List Blk) := fnd (N := net S) (fK S k) (evs (N := net S) c)
include L L'
/-- a coin of k is k's on every chain that knows its id -/
theorem coin_move (N : NoCol (S.c.lim a.B).P) {j}
    (w : ∃ e ∈ evs (N := net S) c', ∃ m ∈ e.2.2.rows S, k.coin S m.2 = true ∧ m.1 = j) (jc : j ∈ (evs (N := net S) c).flatMap (·.2.2.c0 S)) :
    ∃ v ∈ fn S k c, v.1.id = .ofNat j ∧ v.1.kind ≠ 0 := by
  obtain ⟨f, f1, m, f2, f3, rfl⟩ := w
  obtain ⟨_, _, _, a1, a2, a3⟩ := L'.fil f f1 m f2
  obtain ⟨f', w1, w2⟩ := mem_flatMap.1 jc; obtain ⟨m', w2, w3⟩ := c0_mem w2; obtain ⟨_, _, _, b1, b2, b3⟩ := L.fil f' w1 m' w2
  have := id_binds N a2 b2 a1 (w3 ▸ b1); rw [a3, b3] at this
  exact ⟨_, mem_fnd.2 ⟨f', w1, mem_append_right _ (mem_map_of_mem (mem_filter.2 ⟨w2, Option.some.inj this ▸ f3⟩))⟩, congrArg W4.ofNat w3, by dsimp only [cI]; split <;> nofun⟩
theorem apart2 (N : NoCol (S.c.lim a.B).P) (dn : S.c.dn = W4.ofNat) (kc : (heldCs S F k c).Sub a) (k1 : (heldCs S F k' c).Sub a) (k2 : (heldCs S F k' c').Sub a)
    (nl : NC S.net.H (zero S.o) (a.B.map toW)) (A : Apart S k k') {x x'} (m : x ∈ fn S k c) (m' : x' ∈ fn S k' c') : x.1.id ≠ x'.1.id := fun h => by
  rcases fnd_cases m with ⟨d, p, y, q, rfl⟩ | ⟨i, -, q, -, t⟩ <;> rcases fnd_cases m' with ⟨d', p', y', q', rfl⟩ | ⟨i', -, q', -, t'⟩
  · obtain ⟨p, q, -⟩ := raw_ok dn L kc p (nt_raw q); obtain ⟨p', q', -⟩ := raw_ok dn L' k2 p' (nt_raw q'); simp only [HN.calls, openC, keyC, append_subset, cons_subset] at q q'; have n := @NC.args _ _ _ _ L.cx.nc
    have e4 := (n q.1.1.2.1 q'.1.1.2.1 (L.cx.cm q.1.1.1 q'.1.1.1 h).1).2; simp only [cons.injEq, and_true] at e4
    have e5 := p.symm.trans (e4.2.trans p'); simp only [PK.pk, LedgerRules.ChainCircuits.u, L.cx.ok.on] at e5; have e5 := (n q.1.1.2.2.1 q'.1.1.2.2.1 e5).2; simp only [cons.injEq, and_true] at e5
    exact A.1 (cons.inj (n q.1.2.1 q'.1.2.1 e5.1).2).1
  · exact (L'.tag _ (coin_in t')).2 _ ((show y.nt.cm S.o = _ from h.trans q') ▸ (raw_ok dn L kc p (nt_raw q)).2.2.1)
  · exact (L.tag _ (coin_in t)).2 _ ((show y'.nt.cm S.o = _ from h.symm.trans q) ▸ (raw_ok dn L' k2 p' (nt_raw q')).2.2.1)
  · obtain rfl : i = i' := by rw [← (L.tag _ (coin_in t)).1, ← q, h, q', (L'.tag _ (coin_in t')).1]
    obtain ⟨v, u, e, -⟩ := coin_move L L' N t' (coin_in t); exact apart dn L kc k1 nl A m u (q.trans e.symm)
end LedgerRules.HushGames.OnceLinks
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe List
variable {cf : Conf} {X : Xt} {st : Bool}
theorem row_nat (n) : OnceLinks.row (setup cf X) n = (cf.d.hi n).toNat := by
  unfold OnceLinks.row Dial.hi; dsimp only; cases cf.d.up; rfl; simp only [Option.toList_some, map_cons, map_nil, countP_cons, countP_nil, Option.any_some]; rename_i u; cases decide (u.1 ≤ n) <;> rfl
theorem built_hi (nb : cf.d.nb (cf.d.sel false).P.branch = false) {g a k ch x ins pl co p} (b : ((linkK cf X st).fn g).build a k ch x ins pl co = some p) : (x.kind ≠ .lane → (Pl.plan p).isSome) ∧ ∀ y ∈ Pl.plan p, cf.d.nb y.q.hd.branch = cf.d.hi ch.length := by
  obtain ⟨-, -, -, -, _, -, ⟨u, e, -⟩ | ⟨-, _, _, _, -, -, -, -, -, -, _, -, e, s⟩⟩ := build_act (build_sane (cf := cf.for _ _) b).1 <;> rw [e]; exact ⟨(absurd u ·), nofun⟩
  refine ⟨fun _ => rfl, fun _ m => ?_⟩; cases m; simp only [Bq.shows, Bool.and_eq_true, beq_iff_eq] at s; rw [s.1.1.1.1.1.2]; show cf.d.nb (cf.d.sel (cf.d.hi _)).P.branch = _
  cases h : cf.d.hi _; exact nb; unfold Dial.hi at h; unfold Dial.nb; cases e : cf.d.up <;> simp_all
theorem same_end {c D} (k : Clean cf c D) {p p' : Pl} (a : Firm cf c D p) (b : Firm cf c D p') (x : ∀ y ∈ p'.plan, ∀ z ∈ y.q.cells, z.x1 = y.dr.x1) (e : p.txid cf = p'.txid cf) :
    p.plan.map (fun y => (y.q.hd, y.dr.x1)) = p'.plan.map (fun y => (y.q.hd, y.dr.x1)) ∧ p.sec.map (·.exp) = p'.sec.map (·.exp) := by
  have sc (u : (p.sec.map dig).getD .z = (p'.sec.map dig).getD .z) : p.sec.map (·.exp) = p'.sec.map (·.exp) := by
    cases s : p.sec <;> cases t : p'.sec <;> simp only [s, t, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none] at u ⊢
    · exact absurd u.symm (b.sec _ t).2.2.2
    · exact absurd u (a.sec _ s).2.2.2
    · have x := a.sec _ s; have y := b.sec _ t; obtain ⟨_, v⟩ := Option.isSome_iff_exists.1 x.2.1
      exact congrArg some (dig_binds k.lk.nc v (dig_eq k x.1 x.2.1 y.1 y.2.1 u ▸ v)).2.1
  have cr {p p' : Pl} (a : Firm cf c D p) (b : Firm cf c D p') {y} (s : p.plan = some y) (t : p'.plan = none) : y.q.hd.m cf.d.o cf.d.P ≠ (p'.sec.map dig).getD .z := fun e => by
    obtain ⟨z, u, -⟩ := b.free t; obtain ⟨⟨_, _, dv⟩, -⟩ := a.pool y s; obtain ⟨x, m, v⟩ := m_val k dv.hd.1; obtain ⟨_, -, -, -, w⟩ := dig_val k (b.sec z u).1 (b.sec z u).2.1
    rw [u] at e; exact w x m (v.trans e)
  unfold Pl.txid at e; cases s : p.plan <;> cases t : p'.plan <;> simp only [s, t] at e
  · exact ⟨rfl, sc e⟩
  · exact absurd e.symm (cr b a t s)
  · exact absurd e (cr a b s t)
  · obtain ⟨⟨_, ks, d⟩, ⟨z, m, w⟩, l, n, -⟩ := a.pool _ s; obtain ⟨⟨_, ks', d'⟩, -, l', n', -⟩ := b.pool _ t; have h := k.cx.hd d.hd.1 d'.hd.1 d.hd.2 d'.hd.2 e
    refine ⟨congrArg some (Prod.ext h ?_), sc (n.symm.trans (h ▸ n'))⟩; obtain ⟨i, u, rfl⟩ := mem_iff_getElem.1 m; have v := l'.2 ▸ h ▸ l.2 ▸ u
    obtain ⟨⟨_, f, y, -, g⟩, -⟩ := d.cell i _ (getElem?_eq_getElem u); obtain ⟨⟨_, f', y', -, g'⟩, -⟩ := d'.cell i _ (getElem?_eq_getElem v)
    rw [l.1, h] at f; rw [l'.1] at f'; cases (k.cx.copn y y' (Option.some.inj (f.symm.trans f'))).1; exact w.symm.trans (g.symm.trans (g'.trans (x _ t _ (getElem_mem v))))
variable {F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs} {sp} (t : FitH cf X F sp) (t' : FitP cf X F sp) {U : Univ (linkK cf X st).prog} {Y} (i : U.In Y) {a : OnceLinks.Cs}
  (s1 : (heldC cf X st F sp Y).Sub a) (s2 : (planC cf X st F sp Y).Sub a) (gd : OnceLinks.Good (setup cf X) a)
include t' i s2 gd
theorem plan_same {k k' p p'} (h : U.plan k p) (h' : U.plan k' p') (e : Pl.txid cf p = Pl.txid cf p') :
    (Pl.plan p).map (fun y => (y.q.hd, y.dr.x1)) = (Pl.plan p').map (fun y => (y.q.hd, y.dr.x1)) ∧ (Pl.sec p).map (·.exp) = (Pl.sec p').map (·.exp) :=
  same_end (clean t' s2 gd) (firm t' i s2 gd h) (firm t' i s2 gd h') (fun y m => by
    obtain ⟨_, _, -, -, -, _, _, _, _, _, _, _, b⟩ := h'; have := (build_firm (cf := cf.for _ _) b).2.1
    simp only [Pl.says, Option.mem_def.1 m, Option.any_eq_true, Bool.and_eq_true, all_eq_true, beq_iff_eq] at this; obtain ⟨_, -, -, _, -, _, -, w⟩ := this; exact w.2.2) e
theorem law_same {k k' p p'} (h : U.plan k p) (h' : U.plan k' p') (e : Pl.txid cf p = Pl.txid cf p') : (Pl.ins cf p).Perm (Pl.ins cf p') ∧ ∀ l, ConsentProgram.Alive (E := env cf st) p l → ConsentProgram.Alive (E := env cf st) p' l := by
  refine ⟨.of_eq (same_ins (clean t' s2 gd) (firm t' i s2 gd h) (firm t' i s2 gd h') e), fun l => ?_⟩; obtain ⟨u, v⟩ := plan_same t' i s2 gd h h' e
  obtain ⟨_, _ | _, _, _ | _, _⟩ := p <;> obtain ⟨_, _ | _, _, _ | _, _⟩ := p' <;> simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at u v <;> simp [ConsentProgram.Alive, Pl.till, Pl.lives, Pl.hi, u, v]
theorem law_seen {g k c x} (u : U.ch c) : ∀ y ∈ ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k c, x ∈ txids y.2 → x ∈ mined (N := netW cf X) c := by
  have kt := (kept_true t' i s2 gd (e := g) (k := k) u).1; unfold ConsentProgram.keptOf; split; swap; exact fun b m => (kt b m).1.1 x
  intro b m w; rw [ch_eq] at m kt; obtain ⟨_, _, s, rfl⟩ := mem_thin.1 m; have z := (kt _ (mem_chG.2 ⟨_, _, s, rfl⟩)).1; exact z.1 x ((thin_ids w).elim id fun ⟨y, a, b, e⟩ => e ▸ z.2 y a b)
include t
theorem plan_hi {k k0 p p0 g a0 ch x ins pl co} (h : U.plan k p) (h0 : U.plan k0 p0) (b : ((linkK cf X st).fn g).build a0 k0 ch x ins pl co = some p0) (e : Pl.txid cf p0 = Pl.txid cf p) {l}
    (r : OnceLinks.row (setup cf X) ch.length = OnceLinks.row (setup cf X) l) : ∀ y ∈ Pl.plan p, cf.d.nb y.q.hd.branch = cf.d.hi l := fun y m => by
  have u := (plan_same t' i s2 gd h0 h e).1; rw [m] at u; obtain ⟨z, v, w⟩ := Option.map_eq_some_iff.1 u; rw [← (Prod.mk.inj w).1, (built_hi t.nb b).2 z v]
  rw [row_nat, row_nat] at r; revert r; cases cf.d.hi ch.length <;> cases cf.d.hi l <;> simp
include s1
theorem fnd_ins {k p} (f : ConsentProgram.FndA (linkK cf X st) (readK cf X st) U k p) : (Pl.ins cf p).Nodup ∧ Pl.ins cf p ≠ [] ∧ ∃ y g c, (show Ks from k)[(Pl.act p).acct]? = some y ∧ Has cf X st F g k a c ∧ ∀ j ∈ Pl.ins cf p, ∃ v ∈ OnceLinks.fn (setup cf X) y.key c, v.1.id = j := by
  obtain ⟨g, c, _, _, _, x, ins, _, _, h, u, b, n, f⟩ := f; have w := law_ins b; obtain ⟨e, -, z, mi, y, ky, -⟩ := build_act (build_sane (cf := cf.for _ _) b).1
  refine ⟨w.1.nodup_iff.2 n, fun q => z (map_eq_nil_iff.1 (q ▸ w.1).symm.eq_nil), y, g, c, e ▸ ky, ?_⟩
  obtain _ | ⟨b, c⟩ := c; (obtain ⟨_, m⟩ := exists_mem_of_ne_nil _ z; obtain ⟨_, ⟨⟩, -⟩ := f _ m); have H := has (g := g) t i s1 gd h u
  refine ⟨H, fun j m => ?_⟩; obtain ⟨n, m', rfl⟩ := mem_map.1 (w.1.subset m); obtain ⟨_, q, r⟩ := f n m'; obtain ⟨_, _, sf, rfl⟩ := mem_chG.1 (ch_eq _ ▸ q)
  obtain ⟨_, _, v, y1, ⟨_, -, rfl, v1, -⟩, v2⟩ := xs_fnd t gd.ncL H sf n (mem_append_right _ r); have := mi n m'; simp only [Act.mine, Bool.and_eq_true, beq_iff_eq] at this
  rw [this.1.1, getElem?_map, ky] at y1; cases y1; exact ⟨v, v2, v1⟩
omit i s1 in
theorem idx_eq {k : Ks} {g g' c c'} {m n : Nat} {y z v w} (H : Has cf X st F g k a c) (H' : Has cf X st F g' k a c') (p : k[m]? = some y) (q : k[n]? = some z) (u : v ∈ OnceLinks.fn (setup cf X) y.key c) (u' : w ∈ OnceLinks.fn (setup cf X) z.key c') (e : v.1.id = w.1.id) : m = n := by
  have K := (clean t' s2 gd).lk; have ap {g g' c c' y z v w} (H : Has cf X st F g k a c) (H' : Has cf X st F g' k a c') (p : y ∈ k) (q : z ∈ k) A := @OnceLinks.apart2 _ _ _ _ _ _ _ _ H.led H'.led K.nc t.lane.num.2 (H.kc y p) (H.kc z q) (H'.kc z q) gd.ncL A v w
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 p; obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 q; rcases Nat.lt_trichotomy m n with h | h | h
  · exact absurd e (ap H H' (getElem_mem l) (getElem_mem l') (pairwise_iff_getElem.1 H.ap _ _ l l' h) u u')
  · exact h
  · exact absurd e.symm (ap H' H (getElem_mem l') (getElem_mem l) (pairwise_iff_getElem.1 H.ap _ _ l' l h) u' u)
omit t' i s1 s2 gd in
theorem cred_iff {k : Ks} {g c y j} (H : Has cf X st F g k a c) (m : y ∈ k) : j ∈ (HushGames.credit (N := netW cf X) y.key 0 c).map (·.1.id) ↔ ∃ v ∈ OnceLinks.fn (setup cf X) y.key c, (∀ e ∈ evs (N := netW cf X) c, OnceLinks.hX (setup cf X) e v.2 = false) ∧ v.1.id = j := by
  have q := congrArg (map fun i : HushGames.Item W => i.id) (box_eq (OnceLinks.clean t.lane.num.2 H.led (H.kc y m)) (OnceLinks.tie t.lane.num.2 H.led (H.kc y m))); rw [map_map, map_map] at q; rw [credit0]; erw [q]; simp [and_assoc]
omit t t' i s1 s2 gd in
theorem ids_mem {k : Ks} {s c j} : j ∈ (ConsentProgram.ids (readK cf X st) k 0 s c).map (·.1) ↔ ∃ y ∈ k, y.au = s ∧ j ∈ (HushGames.credit (N := netW cf X) y.key 0 c).map (·.1.id) := by
  simp only [ConsentProgram.ids, readK, map_flatMap, mem_flatMap, mem_filter, mem_map (f := AK.key), map_map, beq_iff_eq]; exact ⟨fun ⟨_, ⟨⟨y, p, e⟩, q⟩, r⟩ => ⟨y, p, by subst e; exact ⟨q, r⟩⟩, fun ⟨y, p, q, r⟩ => ⟨_, ⟨⟨y, p, rfl⟩, q⟩, r⟩⟩
omit t' i s1 s2 in
theorem kept_box {k g c} (H : Has cf X st F g k a c) : (viewOf (S := ((linkK cf X st).env g).sys) k (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k c)).box = (viewOf (S := ((linkK cf X st).env g).sys) k (chG (N := netW cf X) (rdK cf X st g) c)).box := by
  rw [ConsentProgram.keptOf, ch_eq]; split; exact thin_box (law_thin g k) (vtie t gd.ncL H).late; rfl
theorem law_acct {g k j y ln lg v x p c} (h : U.host g k) (u : U.ch c) (is : ConsentProgram.Is (linkK cf X st) k j y ln lg v x) (f : ConsentProgram.FndA (linkK cf X st) (readK cf X st) U k p)
    (s : HushGames.sub ((Pl.ins cf p).map id) ((ConsentProgram.ids (readK cf X st) k 0 y.src c).map (·.1)) = true) : (Pl.act p).acct = Act.acct x := by
  obtain ⟨-, z, b, _, _, kb, H', f⟩ := fnd_ins t t' i s1 s2 gd f; obtain ⟨j, m⟩ := exists_mem_of_ne_nil _ z; obtain ⟨w, w1, rfl⟩ := f j m; rw [map_id] at s
  obtain ⟨d, d1, d2, d3⟩ := ids_mem.1 (count_pos_iff.1 (Nat.lt_of_lt_of_le (count_pos_iff.2 m) (of_decide_eq_true (all_eq_true.1 s _ m)))); obtain ⟨n, dn⟩ := getElem?_of_mem d1
  obtain rfl : n = (Pl.act p).acct := by
    cases c with
    | nil => cases d3
    | cons => have H := has (g := g) t i s1 gd h u; obtain ⟨_, q, -, e⟩ := (cred_iff t H d1).1 d3; exact idx_eq t t' s2 gd H H' dn kb q w1 e
  obtain ⟨x0, m0, _, _, _, rfl⟩ := is_act is; have m0 := Option.mem_def.1 m0; simp only [actK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at m0; obtain ⟨n, e, _, -, _, -, _, -, rfl⟩ := m0
  obtain ⟨l, e, -⟩ := findIdx?_eq_some_iff_getElem.1 e; obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 dn; have e := (eq_of_beq e).trans d2.symm; have A := pairwise_iff_getElem.1 H'.ap
  rcases Nat.lt_trichotomy (Pl.act p).acct n with h | h | h; exact absurd e.symm (A _ _ l' l h).1; exact h; exact absurd e (A _ _ l l' h).1
theorem law_heldO {g k j y ln lg v x p c} (h : U.host g k) (u : U.ch c) (B : ConsentProgram.Born (readK cf X st) g k c) (is : ConsentProgram.Is (linkK cf X st) k j y ln lg v x) (f : ConsentProgram.FndA (linkK cf X st) (readK cf X st) U k p) (ac : (Pl.act p).acct = Act.acct x)
    (s : (Pl.ins cf p).all (viewOf (S := ((linkK cf X st).env g).sys) k (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k c)).has = true) : HushGames.sub ((Pl.ins cf p).map id) ((ConsentProgram.ids (readK cf X st) k 0 y.src c).map (·.1)) = true := by
  obtain ⟨nd, -, b, _, _, kb, H', f⟩ := fnd_ins t t' i s1 s2 gd f; rw [map_id]; refine all_eq_true.2 fun j m => decide_eq_true (Nat.le_trans (nodup_iff_count.1 nd j) (count_pos_iff.2 (ids_mem.2 ⟨b, mem_of_getElem? kb, ?_, ?_⟩)))
  · obtain ⟨x0, m0, _, _, _, rfl⟩ := is_act is; exact (act_spec (clean t' s2 gd).mono m0).1 b (ac ▸ kb)
  obtain ⟨e, q, r⟩ := any_eq_true.1 (all_eq_true.1 s j m); obtain _ | ⟨_, c⟩ := c; (cases st <;> cases q); have H := has (g := g) t i s1 gd h u; rw [HostCore.View.held, kept_box t gd H] at q
  obtain ⟨n, _, w, w0, ⟨d, dn, -, w1, -⟩, w2, w3⟩ := (vtie t gd.ncL H).held1 B q; rw [getElem?_map, dn] at w0; cases w0; obtain ⟨z, z1, z2⟩ := f j m; have r := w1.trans (of_decide_eq_true r)
  cases idx_eq t t' s2 gd H H' dn kb w2 z1 (r.trans z2.symm); cases dn.symm.trans kb; exact (cred_iff t H (mem_of_getElem? kb)).2 ⟨w, w2, w3, r⟩
omit t' s2 in
theorem law_dead {g k c s} (h : U.host g k) (u : U.ch c) (B : ConsentProgram.Born (readK cf X st) g k c) : ∀ e ∈ (viewOf (S := ((linkK cf X st).env g).sys) k (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k c)).box,
    e.dead ≠ 0 → Nt.id cf.d e.x ∉ (ConsentProgram.ids (readK cf X st) k 0 s c).map (·.1) := fun e q n m => by
  obtain _ | ⟨_, c⟩ := c; (cases st <;> cases q); have H := has (g := g) t i s1 gd h u; rw [kept_box t gd H] at q; obtain ⟨d, d1, -, d3⟩ := ids_mem.1 m; obtain ⟨j, dn⟩ := getElem?_of_mem d1
  obtain ⟨w, w1, w2, w3⟩ := (cred_iff t H d1).1 d3; obtain ⟨f, f1, _, -, -, f2, -⟩ := (vtie t gd.ncL H).held2 B (i := j) (by rw [getElem?_map, dn]; rfl) w1 w2; obtain ⟨f1, f3⟩ := mem_filter.1 f1
  rw [viewOf_eq] at q f1; cases nd_inj (box_nd _) f1 q (f2.symm.trans w3); exact n (of_decide_eq_true f3)
omit s1 in
theorem law_cross {k j y lg v x g o ch ins pl co p g0 a0 k0 ch0 x0 ins0 pl0 co0 p0 l l'} (is : ConsentProgram.Is (linkK cf X st) k j y false lg v x) (b : ((linkK cf X st).fn g).build o k ch x ins pl co = some p) (h : U.plan k p) (h0 : U.plan k0 p0)
    (b0 : ((linkK cf X st).fn g0).build a0 k0 ch0 x0 ins0 pl0 co0 = some p0) (e : Pl.txid cf p0 = Pl.txid cf p) (r : OnceLinks.row (setup cf X) ch0.length = OnceLinks.row (setup cf X) l') (le : l' ≤ l) (n : OnceLinks.row (setup cf X) l' ≠ OnceLinks.row (setup cf X) l) : Pl.lives cf p l = false := by
  obtain ⟨z, m⟩ := Option.isSome_iff_exists.1 ((built_hi t.nb b).1 (by
    obtain ⟨x0, m0, _, _, _, rfl⟩ := is_act is; have m0 := Option.mem_def.1 m0; simp only [actK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at m0; obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := m0
    simp only [Bool.false_eq_true, ite_false]; split <;> nofun))
  have w := plan_hi t t' i s2 gd h h0 b0 e r z m; rw [row_nat, row_nat] at n
  have : cf.d.hi l' = false ∧ cf.d.hi l = true := by revert n; unfold Dial.hi; cases cf.d.up <;> simp; rename_i u; by_cases u.1 ≤ l' <;> by_cases u.1 ≤ l <;> simp [*] <;> omega
  simp [Pl.lives, Pl.hi, m, w, this]
omit s1 in
theorem law_till (dq : ∀ b ∈ cf.tb.rows, b.d = cf.dq) (pk : ∀ a b, pkOf FixedLane.prim a b < 2 ^ 256) (num : ∀ i < cf.tb.cap, (cf.d.o.num (i : Nat)).toNat = i)
    {G g k p o rd d u r s n y g0 a0 k0 ch x ins pl co p0 l j y' ln lg v x' g' a' ch' ins' pl' co'} (is : ConsentProgram.Is (linkK cf X st) k j y' ln lg v x') (b : ((linkK cf X st).fn g').build a' k ch' x' ins' pl' co' = some p) (h : U.plan k p)
    (c : ConsentProgram.CardOk (linkK cf X st) U G g k u d) (ac : ((linkK cf X st).fn g).cdAcct d = (Pl.act p).acct) (dr : Drew U G u (g.grp, .press r (req o k p rd d)) (.pay s n) y) (h0 : U.plan k0 p0)
    (b0 : ((linkK cf X st).fn g0).build a0 k0 ch x ins pl co = some p0) (e : Pl.txid cf p0 = Pl.txid cf p) (w : OnceLinks.row (setup cf X) ch.length = OnceLinks.row (setup cf X) l) (le : l ≤ s.till) : ConsentProgram.Alive (E := env cf st) p l := by
  obtain ⟨fm, sy, -⟩ := build_firm (cf := cf.for _ _) b; replace fm : p.firm cf k = true := fm; replace sy : p.says cf k = true := sy
  obtain ⟨pa, -⟩ := build_act (build_sane (cf := cf.for _ _) b).1; obtain ⟨x0, m0, _, _, _, rfl⟩ := is_act is; have a2 := (act_spec (clean t' s2 gd).mono m0).2.1
  obtain ⟨-, sd, us, _, pg, -, dv, rd'⟩ := dr.1; obtain ⟨⟨_, sg⟩, dp, ⟨⟩⟩ := Option.map_eq_some_iff.1 dv; obtain ⟨ak, ka, -⟩ := (Option.any_eq_true ..).1 sy
  have mi : Mine cf (sdK cf X sd) d ak := by
    rcases c with ⟨R, f, rfl⟩ | ⟨⟨l, f, un⟩, q, _, _, ⟨-, sd', us', _, _, -, dv, -⟩, -⟩
    · have := (fit_spec f).1; have w := mine_fit (cf := cf.for _ _) dq (sdK cf X sd) f; cases mem_singleton.1 (this ▸ (mem_of_getElem? ka : ak ∈ keysR _ R)); exact ⟨w.1, w.2, w.3⟩
    · cases us.symm.trans us'; obtain ⟨n, f⟩ := keys1_spec f; have lt := n ▸ (List.getElem?_eq_some_iff.1 ka).1; obtain ⟨e, m, sg, lb, f⟩ := f _ lt
      cases un e m (by rw [ac]; simp only [cdAcct, sg, lb]; simp; exact num _ lt); cases f.symm.trans ka
      obtain ⟨q, _ | _ | _ | _ | _ | _⟩ := q <;> obtain ⟨_, dw, e⟩ := Option.map_eq_some_iff.1 dv <;> cases e <;>
        first | exact let w := mine_one (cf := cf.for _ _) (i := 0) dq pk sg (.inl dw); ⟨w.1, w.2, w.3⟩ | exact let w := mine_one (cf := cf.for _ _) (y := ⟨[], [], [], []⟩) dq pk sg (.inr dw); ⟨w.1, w.2, w.3⟩
  obtain ⟨_, ⟨⟩, -, -, -, -, -, t6⟩ := screen (cf := cf) ka sy fm (pa ▸ a2) mi dp rd'; have q := (t6 l).1 le; have hi := plan_hi t t' i s2 gd h h0 b0 e w; have f := firm t' i s2 gd h
  have z s (m : s ∈ p.sec) : l < s.exp := by have := q.2 s m; have := (f.sec s m).2.2.1; omega
  show (p.till = 0 ∨ l ≤ p.till) ∧ p.lives cf l = true; simp only [Pl.lives, Bool.and_eq_true, Option.all_eq_true, decide_eq_true_eq]; refine ⟨?_, ⟨?_, fun y m => (q.1 y m).2⟩, z⟩ <;> cases m : p.plan
  · obtain ⟨s, v, -⟩ := f.free m; simp only [Pl.till, m, Option.mem_def.1 v]; exact .inr (q.2 s v)
  · exact (q.1 _ m).1
  · rfl
  · simp [Pl.hi, m, hi _ m]
theorem law_node {ks k p c b w s x} {quo : OnceLinks.Key → Quo W} {g : HushGames.Cfg (netW cf X)} (s3 : (OnceLinks.nodeCs _ F sp ks Y.blk).Sub a) (h : U.host g k) (ko : ∀ y ∈ (show Ks from k), y.key ∈ ks ∧ OnceLinks.KeyOk (setup cf X) a y.key (quo y.key)) (pl : U.plan k p)
    (f : ConsentProgram.FndA (linkK cf X st) (readK cf X st) U k p) (u : U.ch c) (v : U.blk c b w) (o : OnceLinks.ok (setup cf X) c b w = some s) (m : x ∈ OnceLinks.txsOf (setup cf X) b) (e : x.id = Pl.txid cf p) : (mined (N := netW cf X) (b :: c)).count x.id = 1 ∧
    ∃ y ∈ (show Ks from k).map AK.key, ∃ J : List Nat, J.Nodup ∧ y.t ≤ J.length ∧ ∀ j ∈ J, j < (quo y).ks.length ∧ ∃ vk m, (vk, m) ∈ s ∧ OnceLinks.At (quo y) y j vk ∧ OnceLinks.Msg (setup cf X) a y m x.id := by
  have u' : U.ch (b :: c) := ⟨⟨_, _, v, o⟩, u⟩; have K := clean t' s2 gd; have fm := firm t' i s2 gd pl; have H := has (g := g) t i s1 gd h u'
  obtain ⟨-, z, y, _, _, ky, H', f⟩ := fnd_ins t t' i s1 s2 gd f; obtain ⟨j, mj⟩ := exists_mem_of_ne_nil _ z; obtain ⟨r, r1, r2⟩ := f j mj; have my := mem_of_getElem? ky; obtain ⟨mk, ko⟩ := ko y my
  obtain ⟨w, sg, d, -, rfl, z⟩ := OnceLinks.gd_of u v o; obtain ⟨_, _, _, _, Gr, -⟩ := gr t' i s2 gd u'; have th := tip_has K Gr fm ((has_iff t' d u').1 (e ▸ mem_map_of_mem m)); rw [e]
  have b1 x r (e : x :: r <:+ b :: c) := s3.of_join (mem_flatMap.2 ⟨_, i.blk (z x r e), .head _⟩); have b2 x r (e : x :: r <:+ b :: c) := s3.of_join (mem_flatMap.2 ⟨_, i.blk (z x r e), .tail _ (mem_map_of_mem mk)⟩)
  have ls : OnceLinks.Lis _ F sp w a.D a.D2 (b :: c) := fun x r e => ⟨(b1 x r e).D, (b1 x r e).D2⟩; have l := (b1 _ _ (suffix_refl _)).B; have mo := @OnceLinks.mined_once _ _ _ _ _ _ _ _ t.tie t.lane gd d l ls
  rcases ins_cases K mj with ⟨q, hq, n0⟩ | ⟨q, hq, n, n1, rfl⟩
  · obtain ⟨n, n1, rfl⟩ := mem_map.1 n0; obtain ⟨zb, _, _, -, z1, z2⟩ := th.1 q hq; obtain ⟨⟨_, _, dv⟩, -, -, -, nc⟩ := fm.pool q hq; obtain ⟨bl, e1, e2⟩ := OnceLinks.bodies_eq t.tie d; cases (cons.inj e1).1
    have tx : Pl.txid cf p = zb.b.m cf.d.o X.b0.par := by rw [Pl.txid, hq, t.fit.b0]; exact congrArg (Hd.m cf.d.o cf.d.P) z2
    obtain ⟨x', x1, x2⟩ := ((H.led.blk (suffix_refl _)).2.1 zb.b).1 (e2 ▸ z1); have x3 := (OnceLinks.tx_body x1 x2).2.trans tx.symm; refine ⟨x3 ▸ mo x1 (.inl (Option.isSome_of_eq_some x2)), _, mem_map_of_mem my, ?_⟩
    rcases OnceLinks.fnd_cases r1 with ⟨_, q1, nt, q2, rfl⟩ | ⟨j', -, q1, -, q2⟩; swap
    · obtain ⟨⟨_, _⟩, c1, c2⟩ := nc n n1; exact ((H'.led.tag _ (OnceLinks.coin_in q2)).2 _ ⟨_, c1, (q1.symm.trans r2).trans c2.symm⟩).elim
    obtain ⟨p1, p2, -⟩ := OnceLinks.raw_ok t.lane.num.2 H'.led (H'.kc _ my) q1 (OnceLinks.nt_raw q2); have p2 := append_subset.1 (append_subset.1 p2).1
    obtain rfl : nt.nt = n := by
      obtain ⟨_, _, u, ⟨c, v, rfl⟩, ⟨q, m, rfl⟩, -⟩ := pl
      have z : (fileC cf X st F c.k q).Sub a := s2.of_join (.tail _ (mem_flatMap.2 ⟨_, i.st u, mem_append_left _ (by rw [Option.mem_def.1 v]; exact mem_map_of_mem m)⟩))
      exact K.cx.note (fun _ m => p2.1 (mem_append_left [_, _, _] m)) (fun _ m => z.D (mem_flatMap.2 ⟨_, Option.mem_toList.2 hq, mem_append_right _ (mem_flatMap.2 ⟨n, n1, m⟩)⟩)) r2
    obtain ⟨yb, y1, y2⟩ := mem_map.1 z1; rw [P0, ← t.fit.b0] at dv
    obtain ⟨ms, ⟨J, j1, -, j2, j3⟩, x1, x3⟩ := OnceLinks.plan_auth (OnceLinks.ground (Sh := []) t.tie d gd.nc gd.nc2 ls t.lane.1 l (nil_subset _) gd.ncL).w dv n1 p1 ko.au p2.2 ko.pol (suffix_refl _) y1 (by rw [z2, y2])
    rw [OnceLinks.chOf_len] at j3; exact ⟨J, j1, ko.t ▸ j2, fun j n => let ⟨q, q1, q2⟩ := j3 j n
      ⟨(List.getElem?_eq_some_iff.1 q1).1, _, _, q2, .inl ⟨q, q1, rfl⟩, .inl ⟨x1, fun au r r1 r2 r3 => (x3 au r r1 r2 r3).imp_right fun n => by rw [n, tx, y2]⟩⟩⟩
  · obtain ⟨sx, z1, ⟨-, z2⟩, z3⟩ := th.2 q hq; obtain ⟨_, dq⟩ := Option.isSome_iff_exists.1 (fm.sec q hq).2.1; have z2 := (dig_binds K.lk.nc (z2 ▸ dq) dq).2.2.2.1
    obtain ⟨_, _, _, _, _, e0, e1, rfl, -, -, -, pm⟩ := OnceLinks.blk_perm t.tie t.lane d; cases (cons.inj e0).1; have L := (OnceLinks.lane_base t.tie t.lane gd d l).1
    have sc y (m : y ∈ OnceLinks.lv (setup cf X) (b :: c)) : (TransparentLane.reads (FixedLane.cz.lim a.B)).secs y = (TransparentLane.reads FixedLane.cz).secs y := congrArg (_ ++ ·) (map_congr_left fun x u =>
      congrArg (fun d : Option Nat => (x, FixedLane.cz.dn (d.getD 0), (0 : Int))) (sec_lim (OnceLinks.sec_sub L.2 L.1 m (mem_append_right _ (mem_map_of_mem u)))).1)
    obtain ⟨x', x1, x2⟩ := mem_flatMap.1 (pm.symm.subset (a := sx) (by rw [← sc _ (by rw [e1]; exact .head _)]; show sx ∈ ChainCircuits.Reads.secs _ (_, ChainCircuits.Blk.heads _ X.b0.par _, _); rw [t.fit.b0]; exact z1)); obtain ⟨sz, x3, rfl⟩ := mem_map.1 x2
    have ji : n ∈ x'.ins := mem_flatMap.2 ⟨sz, x3, z2 ▸ n1⟩; have jc := H.led.src (c, b, x') (mem_evs.2 ⟨suffix_refl _, x1⟩) ji; rw [← show x'.id = _ from z3]; refine ⟨mo x1 (.inr (ne_nil_of_mem ji)), _, mem_map_of_mem my, ?_⟩
    rcases OnceLinks.fnd_cases r1 with ⟨_, q1, _, q2, rfl⟩ | ⟨j', -, q1, -, q2⟩
    · exact ((H.led.tag _ jc).2 _ ((show Note.cm _ _ = _ from r2) ▸ (OnceLinks.raw_ok t.lane.num.2 H'.led (H'.kc _ my) q1 (OnceLinks.nt_raw q2)).2.2.1)).elim
    obtain rfl : n = j' := by rw [← (H.led.tag _ jc).1, ← r2, q1, (H'.led.tag _ (OnceLinks.coin_in q2)).1]
    obtain ⟨it, v1, v2, v3⟩ := OnceLinks.coin_move H.led H'.led K.lk.nc q2 jc; have T := OnceLinks.tie t.lane.num.2 H.led (H.kc _ my)
    obtain ⟨J, j1, j2, j3⟩ := OnceLinks.node_lane t.tie t.lane gd d l ko (fun x r e => (b2 x r e).B) x1 v3 (by rw [v2, (H.led.tag _ jc).1]; exact ji)
      (let ⟨e, p, q⟩ := mem_fnd.1 v1; ⟨_, _, (mem_evs.1 p).1, _, (mem_evs.1 p).2, (T.md e p).symm.sub' (mem_map_of_mem q)⟩)
    exact ⟨J, j1, j2, fun j n => (j3 j n).imp_right fun ⟨v, m, x, y, z⟩ => ⟨v, m, x, y, .inr z⟩⟩
/-- LawO, for any LawL that reads places, keys and messages as the net's message definitions do -/
theorem lawO (dq : ∀ b ∈ cf.tb.rows, b.d = cf.dq) (pk : ∀ a b, pkOf FixedLane.prim a b < 2 ^ 256) (num : ∀ i < cf.tb.cap, (cf.d.o.num (i : Nat)).toNat = i) {G ks} {quo : OnceLinks.Key → Quo W} (s3 : (OnceLinks.nodeCs _ F sp ks Y.blk).Sub a)
    (ko : ∀ {k}, Hon U G k → k ∈ ks ∧ OnceLinks.KeyOk (setup cf X) a k (quo k)) (A : LawL U G) (e : A.t = (·.t) ∧ (A.n = fun k => (quo k).ks.length) ∧ (A.At = fun k => OnceLinks.At (quo k) k) ∧ A.Msg = OnceLinks.Msg (setup cf X) a) :
    ConsentProgram.LawO (linkK cf X st) (readK cf X st) U G A :=
  ⟨fun h y => by rw [e.1, e.2.1, e.2.2.1, e.2.2.2]; exact law_node t t' i s1 s2 gd s3 h fun _ m => ko (y _ (mem_map_of_mem m)), law_same t' i s2 gd, fun {_ _ _ o} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => law_till (o := o) t t' i s2 gd dq pk num,
    law_cross t t' i s2 gd, fun h _ u _ is _ => law_acct t t' i s1 s2 gd h u is, fun h _ u B is _ => law_heldO t t' i s1 s2 gd h u B is, law_dead t i s1 gd, fun _ => law_seen t' i s2 gd⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.lawO
