import WalletProgram.PoolAdmission
import WalletProgram.LaneValidity
/-! LawV for plans with a bundle, from the lane's admission. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe List
variable (cf : Conf) (X : Xt) (st : Bool) (F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs)
/-- the one-time key of each file; every key of the seeds -/
def tmpCs (G : HushGames.Env (netW cf X)) (Y : Lst (linkK cf X st).prog) : OnceLinks.Cs := let S := setup cf X; let ls := G.grps.map (·.label); let us := G.seeds.flatMap (OnceLinks.seeds S · ls)
  let ts := Y.st.flatMap fun s => s.2.s.pend.flatMap fun q => (Pl.plan q.plan).toList.map (·.tmp); let hs := G.seeds.flatMap fun s => (OnceLinks.labs S ls).map fun l (i : Nat) => [s.toNat, l, 1, i]
  { D := us.map fun u => (DomainTagNumber.tk, [(X.ask u).1, (X.ask u).2])
    X := ts.map .kg ++ (us.map (.kg <| key S.o · 5 X.b0.alg) ++ hs.flatMap fun h => [.lkg (.ofNat (hN S.net 84 (h 0))) (.ofNat (hN S.net 84 (h 2))), .lane 300 ((h 0).map .ofNat), .lane 300 ((h 2).map .ofNat)]) }
def sentC (Y : Lst (linkK cf X st).prog) : OnceLinks.Cs := .join (Y.st.flatMap fun s => s.2.out.flatMap fun | .send _ f => Y.blk.map fun x => OnceLinks.formCs _ F (x.2.1 :: x.1).length f | _ => [])
structure FitV : Prop where
  (row : ∀ n, cf.tb.at? (OnceLinks.br (setup cf X) n).par.branch = some (OnceLinks.br (setup cf X) n)) (eo : cf.d.eo = false) (vt : ∀ n, (F.at' n).vt.on = false) (law : ∀ n, Nonempty (ChainCircuits.Law (setup cf X).o (F.at' n) (upH (setup cf X).Hs (F.h n))))
/-- the lane's half -/
def Adm (B : W × W → Prop) (c : List OnceLinks.Blk) (i : W) (x : Body W) (z : Option FixedLane.Sc) : Prop := let S := setup cf X; let u := (OnceLinks.state S c).2.1; let ch := OnceLinks.chOf S c
  (x.coin = 0 ∨ ∀ t ∈ Safe.bodies (ch.map (·.1)), t.coin ≠ x.coin) ∧ (i ∉ mined (N := netW cf X) c → toInt x.vbal + x.fee.toNat ≤ counter ch →
    (admitF S.net S.c u (some ⟨i, x.lane, x.coin, toInt x.vbal, x.fee.toNat⟩) z []).isSome = true ∧ ∀ y ∈ z, ∀ s ∈ OnceLinks.laneSigs S (y.tx S.c u.ht i (toInt x.vbal) 0), B s)
/-- a named event, not a listed call (the plan forgets its coin key): no one-time seed of a host is a secret of a device -/
def Tmp (G : HushGames.Env (netW cf X)) (U : Univ (linkK cf X st).prog) : Prop := ∀ {k p y}, U.plan k p → y ∈ Pl.plan p → y.q.tau.isSome → ∀ s ∈ G.seeds, y.tmp ∉ OnceLinks.secret (setup cf X) s (G.grps.map (·.label))
variable {cf X st F} {sp} (t : FitH cf X F sp) (t' : FitP cf X F sp) (tv : FitV cf X F) {U : Univ (linkK cf X st).prog} {G Y} (i : U.In Y) {a : OnceLinks.Cs}
  (s1 : (heldC cf X st F sp Y).Sub a) (s2 : (planC cf X st F sp Y).Sub a) (s3 : (sentC cf X st F Y).Sub a) (s4 : (tmpCs cf X st G Y).Sub a) (gd : OnceLinks.Good (setup cf X) a)
theorem proved_row {S n m} (e : OnceLinks.row S n = OnceLinks.row S m) : OnceLinks.br S n = OnceLinks.br S m ∧ OnceLinks.proved S n = OnceLinks.proved S m := by unfold OnceLinks.proved OnceLinks.rel OnceLinks.hs OnceLinks.br; simp only [e, and_self]
theorem relay_pool {f : Fm cf.d} {y R} (h : relay cf f = true) (e : f.pack.map (·.1) = some [y]) (r : cf.tb.at? y.1.branch = some R) : (∀ tb co, let S := setup cf X; let g : OnceLinks.Form := ⟨y, tb, f.sec, [], co⟩
    ((g.tx S).u S ≤ 64 ∧ cf.m * (g.tx S).u S ≤ g.fee S) ∧ (y.1.As.length ≤ 22 && R.memo.any (·.1.shape R.par (if R.cc then y.1.toHd.rest else y.1.toHd))) = true ∧ ∀ z ∈ f.sec, (z.ins.length ≤ 3 && z.outs.length ≤ 12 && (z.ins.map (·.tris.length)).sum ≤ 14) = true) ∧
    (y.1.leaves.length ≤ R.par.room ∧ y.1.x.toNat = R.par.x y.2.1) ∧ ∀ k ∈ St.cks R.par (fun _ => 0) (⟨0, [], [], [y.2], (), []⟩ : St W Unit) y, k.2 = true := by
  obtain ⟨_, _ | ⟨_, _⟩, s⟩ := f <;> cases e; simp only [relay, Option.bind_some, head?_cons, Option.map_some, r, Option.getD_some, Option.all_some, Option.any_some, Bool.and_eq_true (decide _ && _), Bool.and_eq_true (_ && _ && _)] at h
  refine ⟨fun _ _ => ⟨?_, h.1.2.1.1, fun z m => (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ((Option.all_eq_true ..).1 h.2 z m)).1).1⟩, by simpa using h.1.2.1.2, all_eq_true.1 h.1.2.2⟩
  have := h.1.1; simp only [OnceLinks.Tx.u, OnceLinks.Form.tx, OnceLinks.Form.fee, OnceLinks.Tx.pub, Option.map_some, Option.getD_some, r, Option.map_map, Function.comp_def]; simpa using this
include i s4 gd in
theorem tmp_free (tm : Tmp cf X st G U) {k p y} (h : U.plan k p) (m : y ∈ Pl.plan p) (ta : y.q.tau.isSome) : ∀ sd ∈ G.seeds, OnceLinks.mine (setup cf X) sd (G.grps.map (·.label)) (X.KG y.tmp) = false := fun sd u => Bool.eq_false_iff.2 fun e => by
  have tm := tm h m ta sd u; obtain ⟨_, _, v, -, ⟨q, w, rfl⟩, -⟩ := h
  have k0 : .kg y.tmp ∈ a.list := s4.list (mem_append_right _ (mem_append_left _ (mem_map_of_mem (mem_flatMap.2 ⟨_, i.st v, mem_flatMap.2 ⟨q, w, mem_map_of_mem (Option.mem_toList.2 m)⟩⟩))))
  simp only [OnceLinks.mine, Bool.or_eq_true, any_eq_true, beq_iff_eq] at e; rcases e with ⟨x, n, e | e⟩ | ⟨l, n, e⟩
  · have := OnceLinks.Call.kg.inj (gd.same _ k0 _ (s4.list (mem_append_right _ (mem_append_right _ (mem_append_left _ (mem_map_of_mem (mem_flatMap.2 ⟨sd, u, n⟩)))))) _ rfl rfl (congrArg some e))
    exact tm (mem_append_left _ (.tail _ (.tail _ (.tail _ (mem_flatMap.2 ⟨x, n, .tail _ (this ▸ .head _)⟩)))))
  · exact nomatch gd.same _ k0 _ (OnceLinks.Cs.pool (.inl (s4.D (mem_map_of_mem (mem_flatMap.2 ⟨sd, u, n⟩))))) _ rfl rfl (congrArg some e)
  · exact nomatch gd.same _ k0 _ (s4.list (mem_append_right _ (mem_append_right _ (mem_append_right _ (mem_flatMap.2 ⟨_, mem_flatMap.2 ⟨sd, u, mem_map_of_mem n⟩, .head _⟩))))) _ rfl rfl
      (by simp only [OnceLinks.Call.val, hN, W4.ofNat_toNat]; exact congrArg some ((congrArg W4.ofNat e).trans (W4.ofNat_toNat _)))
include t t' tv i s1 s2 s3 s4 gd
set_option maxHeartbeats 400000 in
theorem valid_pool (tm : Tmp cf X st G U) {B g k c w an f sg fee} {q : (env cf st).Q} (Z : (Pl.plan q.plan).isSome) (h : U.host g k) (u : U.ch c) (bn : ConsentProgram.Born (readK cf X st) g k c) (pl : U.plan k q.plan) (fa : ConsentProgram.FndA (linkK cf X st) (readK cf X st) U k q.plan)
    (du : (viewOf (S := ((linkK cf X st).env g).sys) k (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k c)).due q = true) (my : Pl.may cf q.plan q.first c.length an = true) (n0 : an ≠ 0) (ac : (c.reverse[an - 1]?).map (·.1.anc) = some (Fm.anc f))
    (pv : ConsentProgram.Prv (linkK cf X st) (readK cf X st) U k q.plan sg fee an f) (is : isF w f = true) (wi : ConsentProgram.Wire (linkK cf X st) (readK cf X st) U B k (U.plan k) w) (se : ∃ g s, ∃ h : ConsentProgram.Host (linkK cf X st) g, U.st ⟨g, h⟩ ∧ .send s (formK cf w) ∈ h.out)
    (room : c.length + 1 < 2 ^ cf.d.P.dH) (adm : ∀ y ∈ Pl.plan q.plan, ∀ b : Body W, b.toHd = y.q.hd → Adm cf X B c (Pl.txid cf q.plan) b f.sec) :
    (∃ s, OnceLinks.takes (setup cf X) c (formK cf w) = some s ∧ ∀ z ∈ s, B z ∨ ∀ sd ∈ G.seeds, OnceLinks.mine (setup cf X) sd (G.grps.map (·.label)) z.1 = false) ∧ ((formK cf w).spends (setup cf X)).Perm ((Pl.ins cf q.plan).map id) := by
  obtain ⟨g', _, _, -, -, pv⟩ := pv; have rl : relay cf f = true := (Option.filter_eq_some_iff.1 pv).2; obtain ⟨w1, w2, ⟨y, hy, b, v, rfl, ⟨fp, av, sv⟩, bv, hd, tx, -⟩ | ⟨z, -⟩⟩ := form_wire (cf := cf.for _ _) pv is; swap; simp [z] at Z
  obtain ⟨x, e, xa⟩ := Option.map_eq_some_iff.1 ac; obtain ⟨r, sf, rn⟩ : ∃ r, x :: r <:+ c ∧ an = r.length + 1 := by
    obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 e; refine ⟨(c.reverse.take (an - 1)).reverse, reverse_prefix.1 ?_, by simp at l ⊢; omega⟩; rw [reverse_cons, reverse_reverse, take_append_getElem]; exact take_prefix ..
  obtain _ | ⟨b0, c⟩ := c; simp at sf
  have K := clean t' s2 gd; have fm := firm t' i s2 gd pl; have H := has (g := g) t i s1 gd h u; obtain ⟨⟨_, _, ub, o⟩, u'⟩ := id u; obtain ⟨wt, sg, d, -, -, z⟩ := OnceLinks.gd_of u' ub o
  have b1 x r (e : x :: r <:+ b0 :: c) := s1.of_join (mem_flatMap.2 ⟨_, i.blk (z x r e), .head _⟩); obtain ⟨⟨_, _, dv⟩, -, wh, -, nc⟩ := fm.pool y hy; rw [P0, ← t.fit.b0] at dv
  simp only [Pl.may, Pl.hi, Option.mem_def.1 hy, Option.all_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at my; generalize el : (b0 :: c).length = l at my room
  have br : b.branch = (OnceLinks.br (setup cf X) l).par.branch := by
    obtain ⟨_, _, -, -, -, _, _, _, _, _, _, _, bd⟩ := pl; rw [t.fit.par, ← my.1.1.1, (built_hi t.nb bd).2 y hy, show b.branch = _ from congrArg Hd.branch hd]
    obtain ⟨-, -, -, -, _, -, ⟨-, e, -⟩ | ⟨-, _, _, _, -, -, -, -, -, -, _, -, e, s⟩⟩ := build_act (build_sane (cf := cf.for _ _) bd).1 <;> cases e.symm.trans hy; simp only [Bq.shows, Bool.and_eq_true, beq_iff_eq] at s; exact s.1.1.1.1.1.2
  have fy : (formK cf (.inl v)).y = some (b, an, f.anc) := by show Option.map _ (bodyOf cf.d v) = _; erw [bv, av]; rfl
  have fs : (formK cf (.inl v)).sec = f.sec := sv; have fmm : (formK cf (.inl v)).mm = [] := rfl
  obtain ⟨q', _, f', _, _, _, _, mk, pl', -, ⟨-, -, sd⟩, -⟩ := wi; replace mk : makeK .. = _ := mk; unfold makeK at mk; split at mk; swap; (obtain ⟨_, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 mk)
  rename_i y' _ a' hy' _ ka'; have ck := (Option.filter_eq_some_iff.1 (Option.ite_none_right_eq_some.1 mk).2).2; clear mk; simp only [checkK, fy, Option.any_some, Option.toList_some] at ck; generalize formK cf (.inl v) = Φ at *
  have rw0 := proved_row (S := setup cf X) (n := if cf.d.nb b.branch then (cf.d.up.map (·.1)).getD 0 else 0) (m := l) (by
    rw [row_nat, row_nat, show b.branch = _ from congrArg Hd.branch hd, my.1.1.1]; have := t'.h0; cases e : cf.d.hi l; exact congrArg _ this; unfold Dial.hi at e ⊢; cases e' : cf.d.up <;> simp_all)
  simp only [rw0, Bool.and_eq_true, all_eq_true, Option.any_eq_true, beq_iff_eq, contains_iff_mem, Pack.facts, flatMap_singleton] at ck; obtain ⟨⟨c1, c2⟩, s, pr, c3⟩ := ck
  obtain ⟨r1, r3, r4⟩ := relay_pool (X := X) rl fp (br ▸ tv.row l); obtain ⟨ad1, ad2⟩ := adm y hy b hd; obtain ⟨law⟩ := tv.law l; obtain ⟨du, vo⟩ := Bool.and_eq_true_iff.1 du; obtain ⟨_, _, hs, us, se⟩ := se; rw [t.tie.par] at r3 r4 c2; subst el
  have fc : (OnceLinks.formCs _ F (b0 :: c).length Φ).Sub a := s3.of_join (mem_flatMap.2 ⟨_, i.st us, mem_flatMap.2 ⟨_, se, mem_map.2 ⟨_, i.blk ub, rfl⟩⟩⟩)
  refine (OnceLinks.pool_takes t.tie t.lane gd d (fun x r e => ⟨(b1 x r e).D, (b1 x r e).D2⟩) (b1 _ _ (suffix_refl _)).B law (by show _ < 2 ^ X.b0.par.dH; rw [t.fit.b0]; exact room) fy
    fc (tv.vt _) pr c2 r4 r3.1 ?_ ?_ sf (Prod.ext rn xa.symm) dv hd.symm wh (fun n m => ?_) ad1).elim fun p1 ⟨⟨p2, p3⟩, p4⟩ => ?_; rotate_right
  · have tx : b.m cf.d.o X.b0.par = Pl.txid cf q.plan := by rw [t.fit.b0]; exact tx
    obtain ⟨a1, a2⟩ := ad2 (fun m => by
      obtain ⟨_, _, sf, -, m⟩ := mined_has t' i s2 gd u m; obtain ⟨_, _, _, _, Gr, -⟩ := gr t' i s2 gd (suf_ch u sf); obtain ⟨z, _, _, -, z1, z2⟩ := (tip_has K Gr fm m).1 y hy; obtain ⟨_, m, e⟩ := mem_map.1 z1
      exact p3 _ (StandaloneCircuits.inb (OnceLinks.ch_suf sf) m) (e ▸ z2)) p2
    obtain ⟨Fy, tb, Fs, mm, co⟩ := Φ; cases fy; cases fs; cases fmm; refine ⟨⟨s ++ _, Option.bind_eq_some_iff.2 ⟨(), if_pos ?_, Option.bind_eq_some_iff.2 ⟨s, pr, rfl⟩⟩, forall_mem_append.2 ⟨fun z m => ?_, fun z m => .inl ?_⟩⟩, ?_⟩
    · have r := r1 tb co; have hd : (ChainCircuits.Blk.heads cf.d.o (OnceLinks.br (setup cf X) (b0 :: c).length).par [[(b, an, f.anc)]]).head? = some ⟨Pl.txid cf q.plan, b.lane, b.coin, toInt b.vbal, b.fee.toNat⟩ := by rw [← tx, t.tie.par]; rfl
      simp only [Bool.and_eq_true (_ && _), Option.toList_some, all_cons, all_nil, Bool.and_true]; exact ⟨⟨⟨⟨⟨Bool.and_eq_true_iff.2 ⟨p1, hd ▸ a1⟩, beq_iff_eq.2 c1⟩, decide_eq_true r.1.1⟩, decide_eq_true r.1.2⟩, r.2.1⟩, (Option.all_eq_true ..).2 r.2.2⟩
    · have := c3 z m; split at this; exact .inr (eq_of_beq this ▸ tmp_free i s4 gd tm pl' hy' ‹_›); simp only [any_eq_true, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at this; obtain ⟨j, m, ⟨_, k1, k2⟩, _, k3, k4⟩ := this
      obtain ⟨e, _, _, _, _, _, _, _, bz, go, pc, -⟩ := sd j m; obtain ⟨_, ka, -, go, -⟩ := good_sound go; cases ka'.symm.trans ka; obtain ⟨g1, _, g2, g3⟩ := go _ hy' (by simp_all); rw [g1] at k3; cases mem_singleton.1 k3
      cases (show _ = _ from pc ▸ k1).symm.trans g2; rw [ver, if_neg (by simp [tv.eo])] at g3; refine .inl (bz _ ?_); revert g3; show (oraK ..).ver _ _ _ = _ → _; unfold oraK; cases Eg.lie e <;> exact fun g => contains_iff_mem.1 (by obtain ⟨_, _⟩ := z; cases k2; cases k4; exact g)
    · obtain ⟨x, v, m⟩ := mem_flatMap.1 m; exact a2 x (Option.mem_toList.1 v) z (tx ▸ m)
    · have nd := (fnd_ins t t' i s1 s2 gd fa).1; rw [map_id]; unfold Pl.ins at nd ⊢; rw [hy] at nd ⊢; simp only [Option.toList_some, flatMap_singleton] at nd ⊢
      refine .append ((perm_ext_iff_of_nodup (nodup_eraseDups _) (nodup_append.1 nd).1).2 fun j => mem_eraseDups.trans (p4 j)) (.of_eq ?_); revert w1 w2; show _ → _ → map _ (flatMap _ (f.sec.map _).toList) = _; generalize f.sec = fs
      cases fs <;> cases Pl.sec q.plan <;> simp only [ids] <;> intro w1 w2 <;> cases w2; rfl; obtain ⟨_, ⟨⟩, -, e, -⟩ := w1 _ rfl; simp only [Option.map_some, Option.toList_some, flatMap_singleton, e, map_map]; rfl
  · have ln := kept_len (cf := cf) (X := X) (st := st) (g := g) (k := k) (b0 :: c); simp only [View.void, viewOf_eq, ln, Pl.till, Option.mem_def.1 hy, ← hd, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff] at vo
    exact vo.1.2.imp (fun h => UInt64.toNat_inj.1 (by simpa using h)) fun h => by simpa using h
  · rw [show b.x.toNat = _ from r3.2]; show _ ≤ cf.d.hs.exp (X.b0.par.x an); rw [t.fit.b0]; exact my.2.1.2
  · obtain ⟨e, q1, r⟩ := any_eq_true.1 (all_eq_true.1 du _ (mem_append_left _ (mem_flatMap.2 ⟨y, Option.mem_toList.2 hy, mem_map_of_mem m⟩))); rw [HostCore.View.held, kept_box t gd H] at q1
    obtain ⟨_, _, w, w0, ⟨ak, dn, -, w1, -⟩, w2, w3⟩ := (vtie t gd.ncL H).held1 bn q1; rw [getElem?_map, dn] at w0; cases w0; have r := w1.trans (of_decide_eq_true r)
    rcases OnceLinks.fnd_cases w2 with ⟨_, q1, nt, q2, rfl⟩ | ⟨j', -, q1, -, q2⟩; swap
    · obtain ⟨⟨_, _⟩, c1, c2⟩ := nc n m; exact ((H.led.tag _ (OnceLinks.coin_in q2)).2 _ ⟨_, c1, (q1.symm.trans r).trans c2.symm⟩).elim
    obtain ⟨p1, p2, -⟩ := OnceLinks.raw_ok t.lane.num.2 H.led (H.kc _ (mem_of_getElem? dn)) q1 (OnceLinks.nt_raw q2); have p2 := (append_subset.1 (append_subset.1 p2).1).1
    obtain rfl : nt.nt = n := by
      obtain ⟨_, _, u, ⟨c, v, rfl⟩, ⟨q, mq, e⟩, -⟩ := pl
      have z : (fileC cf X st F c.k q).Sub a := s2.of_join (.tail _ (mem_flatMap.2 ⟨_, i.st u, mem_append_left _ (by rw [Option.mem_def.1 v]; exact mem_map_of_mem mq)⟩))
      exact K.cx.note (fun _ m => p2 (mem_append_left [_, _, _] m)) (fun _ j => z.D (mem_flatMap.2 ⟨_, Option.mem_toList.2 (e ▸ hy), mem_append_right _ (mem_flatMap.2 ⟨n, m, j⟩)⟩)) r
    refine ⟨_, p2, p1, fun t m => ?_⟩; obtain ⟨bl, m1, m2⟩ := mem_flatMap.1 m; obtain ⟨r, sf⟩ := split_mem m1; obtain ⟨x, x1, x2⟩ := ((H.led.blk sf).2.1 t).1 m2
    have := w3 (r, bl, x) (mem_evs.2 ⟨sf, x1⟩); simp only [OnceLinks.nI, OnceLinks.hX, Option.mem_def.1 x2, Option.any_some] at this; exact this
/-- LawV, all plans -/
theorem lawV (s5 : (leaveC cf X st Y).Sub a) (room : ∀ c, U.ch c → c.length + 1 < 2 ^ cf.d.P.dH) (tm : Tmp cf X st G U) : ConsentProgram.LawV (linkK cf X st) (readK cf X st) U G fun _ => True :=
  fun {B g k c w an f sg fee pv q} _ h hn u Bn pl fa kn du my lv n0 ac p sd is wi se => by
  cases z : Pl.plan q.plan
  · refine lawV_lane t t' i s1 s2 s5 gd (fun b c u => ?_) z h hn u Bn pl fa kn du my lv n0 ac p sd is wi se
    obtain ⟨⟨_, _, ub, o⟩, u'⟩ := id u; obtain ⟨wt, sg, d, -, -, z⟩ := OnceLinks.gd_of u' ub o; have b1 x r (e : x :: r <:+ b :: c) := s1.of_join (mem_flatMap.2 ⟨_, i.blk (z x r e), .head _⟩); obtain ⟨law⟩ := tv.law (b :: c).length
    exact OnceLinks.pool_nil t.tie t.lane gd d (fun x r e => ⟨(b1 x r e).D, (b1 x r e).D2⟩) (b1 _ _ (suffix_refl _)).B law (by show _ < 2 ^ X.b0.par.dH; rw [t.fit.b0]; exact room _ u)
  · refine valid_pool t t' tv i s1 s2 s3 s4 gd tm (Option.isSome_of_eq_some z) h u Bn pl fa du my n0 ac p is wi se (room _ u) fun y hy b e => ?_
    obtain _ | ⟨_, c⟩ := c; cases ac; exact adm t t' i s1 s2 s5 gd h u Bn pl fa du my p sd hy e
omit t' tv i s1 s2 s3 s4 gd
theorem sentC_wf (Y) : (sentC cf X st F Y).Wf (setup cf X) := .join (forall_mem_flatMap.2 fun _ _ => forall_mem_flatMap.2 fun o _ => by split; exact forall_mem_map.2 fun _ _ => OnceLinks.formCs_wf t.tie _ _; nofun)
omit t
theorem tmpCs_wf (G Y) : (tmpCs cf X st G Y).Wf (setup cf X) := ⟨forall_mem_map.2 fun _ _ => (by decide : DomainTagNumber.tk < 64 ∨ 128 ≤ DomainTagNumber.tk ∧ DomainTagNumber.tk < 512), nofun, nofun, forall_mem_append.2 ⟨forall_mem_map.2 fun _ _ => rfl, forall_mem_append.2 ⟨forall_mem_map.2 fun _ _ => rfl,
  forall_mem_flatMap.2 fun h m => have v x u : x ∈ (tmpCs cf X st G Y).list := mem_append_right _ (mem_append_right _ (mem_append_right _ (mem_flatMap.2 ⟨h, m, u⟩)))
    forall_mem_cons.2 ⟨all_eq_true.2 (forall_mem_cons.2 ⟨any_eq_true.2 ⟨_, v _ (.tail _ (.head _)), by simp [hN, W4.ofNat_toNat]⟩, forall_mem_singleton.2 (any_eq_true.2 ⟨_, v _ (.tail _ (.tail _ (.head _))), by simp [hN, W4.ofNat_toNat]⟩)⟩), by simp [OnceLinks.Call.form]⟩⟩⟩⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.lawV
