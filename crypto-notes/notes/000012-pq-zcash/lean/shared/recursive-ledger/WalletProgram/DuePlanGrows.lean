import WalletProgram.DefaultPlanLaw
/-! LawD.grow on linkK: a due plan stays due while no own payment takes its inputs. -/
variable [WalletNet.Prims]
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe LedgerRules.Safe.Fam LedgerRules.Safe.StandaloneCircuits
variable {S : Setup} {F : Fam S.o S.b0.par S.Hs} {sp w sg} {a : Cs} {b : Blk} {c : List Blk}
/-- a mined body that hits a filed note spends it, and any whole request of that txid shows it -/
theorem hit_acts (ti : Tie S F sp) (lo : LaneOk S) (gd : Good S a) (g : Gd S w sg (b :: c)) (ls : Lis S F sp w a.D a.D2 (b :: c)) (l : ∀ r, r <:+ b :: c → blkL S r ⊆ a.B) {J} {x : HN W4} (pk : x.2.pk = x.1.pk S.o S.b0.par)
    (k : x.calls (F.N 0).sc J ⊆ a.D) {u v} (mu : u ∈ (evs (N := net S) (b :: c)).flatMap (un S)) (lf : x.2.cm S.o ∈ u.2.2) (mv : v ∈ (evs (N := net S) (b :: c)).flatMap (un S)) (h : v.hit S.o S.b0.par S.Hs J x) : ∀ t ∈ v.2.1, mC S.o t.toHd ⊆ a.D ∧
    ∀ {au q ks}, Dev S.o S.b0.par a.D au q ks → q.lo = 0 ∧ q.cells.length = q.hd.As.length → q.hd.m S.o S.b0.par = t.m S.o S.b0.par → x.2.cm S.o ∈ (q.acts true).map (·.cm S.o) := by
  obtain ⟨lk, H⟩ := oks ti g gd.nc gd.nc2 ls fun r s => (lane (Sh := []) ti lo.1 (g.suf s) (l r s) (nil_subset _) gd.ncL).2.2; have H := H _ (suffix_refl _); have c0 : Cx S.o S.b0.par a.D := ⟨gd.nc, ti.num, ti.ok⟩
  have p := (un_perm ti lo (G := (mix S F sp).split _ gd.nc2) (lk := lk) g).subset; obtain ⟨u, mu', rfl⟩ := mem_map.1 (p mu); obtain ⟨v, mv', rfl⟩ := mem_map.1 (p mv); have oc : cmC S.o _ _ _ ∈ a.D := k (.head _)
  obtain ⟨_, n, md, nc, e⟩ : ∃ t n, Made ((mix S F sp).split _ gd.nc2) _ _ t n ∧ cmC S.o n.k n.psi n.v ∈ a.D ∧ n.cm S.o = x.2.cm S.o := by
    rcases mem_append.1 mu' with m | m <;> obtain ⟨z, mz, rfl⟩ := mem_map.1 m
    · obtain ⟨n, q, e⟩ := (H.body z mz).1.leaf (cx c0 _) lf ⟨_, oc, rfl⟩; exact ⟨_, n, .inl ⟨z, mz, rfl, q⟩, ((H.body z mz).1.made (cx c0 _) q).1, e⟩
    · exact ⟨_, _, .inr mz, (H.mint z mz).1, (mem_singleton.1 lf).symm⟩
  rcases mem_append.1 mv' with m | m <;> obtain ⟨z, mz, rfl⟩ := mem_map.1 m <;> obtain ⟨_, ⟨⟩, d, mg, h⟩ := h; rintro _ ⟨⟩
  obtain ⟨bo, an⟩ := H.body z mz; obtain ⟨y, ma, rfl⟩ := bo.pair (cx c0 _) mg; obtain ⟨s, -, nt⟩ := Fam.hit c0 bo pk k ma h; obtain ⟨_, -, n', m', q', -, -, f, -⟩ := H.birth c0 bo an s
  cases H.psi c0 m' md (f.trans ((congrArg (·.psi) nt).trans (c0.cm nc oc e).2.1.symm)); refine ⟨mC_sub bo.hd, fun dv wh em => ?_⟩; have hd := c0.hd dv.hd.1 (mC_sub bo.hd) dv.hd.2 bo.short em
  have iq := ((cx c0 z.t).shown bo ((cx c0 z.t).dev c0 dv) hd).ins; rw [rng, wh.1, wh.2, hd, ← range_eq_range'] at iq; rw [iq.trans mv_ins.symm]
  exact mem_map.2 ⟨_, mem_map_of_mem s, (note_cm (mem_filter.1 s).2).trans (q'.symm.trans e)⟩
end LedgerRules.HushGames.OnceLinks
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe List
variable {cf : Conf} {X : Xt} {st : Bool} {F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs} {sp} (t : FitH cf X F sp) (t' : FitP cf X F sp) {U : Univ (linkK cf X st).prog} {Y} (i : U.In Y) {a : OnceLinks.Cs}
  (s1 : (heldC cf X st F sp Y).Sub a) (s2 : (planC cf X st F sp Y).Sub a) (gd : OnceLinks.Good (setup cf X) a)
include t t' i s1 s2 gd
theorem law_grow {g k b c} {q : (env cf st).Q} (h : U.host g k) (pl : U.plan k q.plan) (ne : Pl.ins cf q.plan ≠ []) (pu : ∀ s ∈ Pl.sec q.plan, s.ins = []) (u : U.ch (b :: c)) (bn : ConsentProgram.Born (readK cf X st) g k c) (bl : g.born ≤ c.length)
    (du : (viewOf (S := ((linkK cf X st).env g).sys) k (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k c)).due q = true) (lv : c.length + 1 ≤ Pl.till q.plan ∧ Pl.lives cf q.plan (c.length + 1) = true)
    (sp' : ∀ y ∈ (show Ks from k).map AK.key, ∀ x ∈ spentIn (N := netW cf X) y 0 c b, ∃ k p, U.plan k p ∧ x = Pl.txid cf p ∧ ∀ j ∈ Pl.ins cf p, j ∉ Pl.ins cf q.plan) :
    (viewOf (S := ((linkK cf X st).env g).sys) k (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k (b :: c))).due q = true := by
  have B : ConsentProgram.Born (readK cf X st) g k (b :: c) := ⟨bn, fun l => by omega⟩; have H := has (g := g) t i s1 gd h u; have K := clean t' s2 gd; have fm := firm t' i s2 gd pl; obtain ⟨⟨_, _, ub, o⟩, u'⟩ := id u
  obtain ⟨wt, sg, d, -, -, z⟩ := OnceLinks.gd_of u' ub o; have b1 x r (e : x :: r <:+ b :: c) := s1.of_join (mem_flatMap.2 ⟨_, i.blk (z x r e), .head _⟩); have ls : OnceLinks.Lis _ F sp wt a.D a.D2 (b :: c) := fun x r e => ⟨(b1 x r e).D, (b1 x r e).D2⟩
  have key j (m : j ∈ Pl.ins cf q.plan) : ∃ (n : Nat) (y : AK), (show Ks from k)[n]? = some y ∧ ∃ x ∈ OnceLinks.fn (setup cf X) y.key (b :: c), (∀ e ∈ evs (N := netW cf X) (b :: c), OnceLinks.hX (setup cf X) e x.2 = false) ∧ x.1.id = j := by
    obtain ⟨e, q1, r⟩ := any_eq_true.1 (all_eq_true.1 (Bool.and_eq_true_iff.1 du).1 j m); obtain _ | ⟨b0, c⟩ := c; (cases st <;> cases q1); have H0 := has (g := g) t i s1 gd h u'; rw [HostCore.View.held, kept_box t gd H0] at q1
    obtain ⟨n, _, x, w0, ⟨y, dn, -, w1, -⟩, w2, w3⟩ := (vtie t gd.ncL H0).held1 bn q1; rw [getElem?_map, dn] at w0; cases w0; have r := w1.trans (of_decide_eq_true r); have my := mem_of_getElem? dn
    replace w2 : x ∈ OnceLinks.fn (setup cf X) y.key (b :: b0 :: c) := mem_fnd.2 ((mem_fnd.1 w2).imp fun _ ⟨p, v⟩ => ⟨mem_append_right _ p, v⟩)
    refine ⟨n, y, dn, x, w2, fun e me => (mem_append.1 me).elim (fun m1 => Bool.eq_false_iff.2 fun hx => ?_) (w3 e), r⟩; obtain ⟨tx, mt, rfl⟩ := mem_map.1 (mem_reverse.1 m1)
    obtain ⟨y0, hy, n0⟩ := (ins_cases K m).resolve_right fun ⟨s, v, _, p, _⟩ => by simp [ids, pu s v] at p
    obtain ⟨nt0, n1, n2⟩ := mem_map.1 n0; obtain ⟨⟨_, _⟩, c1, c2⟩ := (fm.pool y0 hy).2.2.2.2 nt0 n1
    obtain ⟨_, p1, nt, p2, rfl⟩ := (OnceLinks.fnd_cases w2).resolve_right fun ⟨_, _, v, _, p⟩ => (H.led.tag _ (OnceLinks.coin_in p)).2 _ ⟨_, c1, (v.symm.trans r).trans (c2.trans n2).symm⟩
    obtain ⟨r1, r2, -, v, r3, -, r5⟩ := OnceLinks.raw_ok t.lane.num.2 H.led (H.kc _ my) p1 (OnceLinks.nt_raw p2); obtain ⟨v', z1, -, z3⟩ := OnceLinks.hit_un H.led me hx; obtain ⟨bd, hb, -⟩ := (Option.any_eq_true ..).1 hx
    obtain ⟨mc, ac⟩ := OnceLinks.hit_acts t.tie t.lane gd d ls (fun r s => by cases r; exact nil_subset _; exact (b1 _ _ s).B) r1 r2 (mem_flatMap.2 ⟨_, p1, r3⟩) r5 (mem_flatMap.2 ⟨_, me, z1⟩) z3 bd (by
      obtain ⟨_, p, -⟩ := z3; rcases mem_append.1 z1 with s | s <;> obtain ⟨_, s', rfl⟩ := mem_map.1 s; exact (Option.mem_toList.1 s').symm.trans hb; cases p)
    have id := (OnceLinks.tx_body mt hb).2; rcases mem_append.1 ((spent_iff (OnceLinks.clean t.lane.num.2 H.led (H.kc y my)) (OnceLinks.tie t.lane.num.2 H.led (H.kc y my))).2 ⟨_, me, rfl, _, w2, hx⟩) with s | s
    · obtain ⟨_, p', pl', e, dj⟩ := sp' _ (mem_map_of_mem my) _ s; have f' := firm t' i s2 gd pl'; replace e : bd.m cf.d.o X.b0.par = _ := id.symm.trans e; unfold Pl.txid at e; cases v : Pl.plan p' <;> simp only [v] at e
      · obtain ⟨s, w, -⟩ := f'.free v; obtain ⟨x, p, j⟩ := m_val K mc; obtain ⟨_, -, -, -, n⟩ := dig_val K (f'.sec s w).1 (f'.sec s w).2.1; rw [w, t.fit.b0] at e; exact n x p (j.trans e)
      · obtain ⟨⟨_, _, dv⟩, -, wh, -⟩ := f'.pool _ v; rw [P0, ← t.fit.b0] at dv
        exact dj j (mem_append_left _ (mem_flatMap.2 ⟨_, Option.mem_toList.2 v, r ▸ ac dv wh (Eq.trans (b := Hd.m cf.d.o cf.d.P _) (by show Hd.m _ X.b0.par _ = _; rw [t.fit.b0]; rfl) e.symm)⟩)) m
    · obtain ⟨e, _, sf, ei, -⟩ := spent_mem.1 s; have me := mem_evs.1 (sf.subset (.head _)); have one := OnceLinks.mined_once t.tie t.lane gd d (b1 _ _ (suffix_refl _)).B ls mt (.inl (Option.isSome_of_eq_some hb))
      have p1 : 0 < ((OnceLinks.txsOf (setup cf X) b).map (·.id)).count tx.id := count_pos_iff.2 (mem_map_of_mem mt); have p2 : 0 < (mined (N := netW cf X) (b0 :: c)).count tx.id := count_pos_iff.2 (mem_flatMap.2 ⟨_, me.1.subset (.head _), mem_map.2 ⟨_, me.2, ei⟩⟩)
      exact absurd (count_append.symm.trans one) (Nat.ne_of_gt (Nat.add_le_add p1 p2))
  have hs j (m : j ∈ Pl.ins cf q.plan) : ∃ e ∈ (viewOf (S := ((linkK cf X st).env g).sys) k (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k (b :: c))).held, Nt.id cf.d e.x = j := by
    obtain ⟨n, y, dn, x, w2, w3, r⟩ := key j m; obtain ⟨f, f1, _, -, -, f2, -⟩ := (vtie t gd.ncL H).held2 B (i := n) (by rw [getElem?_map, dn]; rfl) w2 w3; rw [HostCore.View.held, kept_box t gd H]; exact ⟨f, f1, f2.symm.trans r⟩
  have ln := kept_len (cf := cf) (X := X) (st := st) (g := g) (k := k) (b :: c); refine Bool.and_eq_true_iff.2 ⟨all_eq_true.2 fun j m => let ⟨e, p, v⟩ := hs j m; any_eq_true.2 ⟨e, p, decide_eq_true v⟩, ?_⟩
  simp only [View.void, Bool.not_eq_true', Bool.or_eq_false_iff, any_eq_false, Bool.and_eq_true, decide_eq_true_eq, contains_iff_mem]; refine ⟨⟨⟨⟨fun e m ⟨n, v⟩ => ?_, fun x m e => ?_⟩, fun x m _ => ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨_, y, dn, w⟩ := key _ v; have my := mem_of_getElem? dn; exact law_dead t i s1 gd h u B e m n (ids_mem.2 ⟨y, my, rfl, (cred_iff t H my).2 w⟩)
  · rw [viewOf_eq] at m; obtain ⟨_, o1, o2⟩ := mem_stamp.1 ⟨x.2, m⟩; obtain ⟨o, o3, rfl⟩ := mem_map.1 o1; obtain ⟨j, mj⟩ := exists_mem_of_ne_nil _ ne; obtain ⟨f, f1, rfl⟩ := hs j mj
    exact law_spent t t' i s1 s2 gd h u B pl ((Option.some.inj e :) ▸ law_seen t' i s2 gd u o o3 o2) f f1 mj
  · rw [viewOf_eq] at m; obtain ⟨_, -, o⟩ := mem_stamp.1 ⟨x.2, m⟩; cases o
  · rw [viewOf_eq]; dsimp only; rw [ln]; exact Bool.and_eq_false_iff.2 (.inr (decide_eq_false (Nat.not_lt.2 lv.1)))
  · rw [viewOf_eq]; dsimp only; rw [ln]; exact congrArg (!·) lv.2
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.law_grow
