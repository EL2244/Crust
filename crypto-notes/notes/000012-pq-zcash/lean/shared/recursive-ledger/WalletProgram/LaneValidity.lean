import WalletProgram.PlanOnceLaw
import WalletProgram.HostTestAdmission
import WalletProgram.QuietLaws
/-! LawV on linkK: the lane's half. -/
variable [WalletNet.Prims]
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe _root_.Lane
variable {S : Setup} {F : Fam S.o S.b0.par S.Hs} {sp w sg} {a : Cs} {b : Blk} {c : List Blk} (ti : Tie S F sp) (lo : LaneOk S) (gd : Good S a) (g : Gd S w sg (b :: c)) (l : blkL S (b :: c) ⊆ a.B)
theorem lv_lenV : ∀ c, (lv S c).length = c.length | [] => rfl | _ :: c => congrArg (· + 1) (lv_lenV c)
include ti lo gd g l
theorem lane_run : (laneBuilt S.o (S.c.lim a.B)).Run (lv S (b :: c)) (state S (b :: c)).2.1 ∧ ∀ e ∈ evs (N := net S) (b :: c), ∀ z ∈ e.2.2.sec, ∃ y, y :: lv S e.1 <:+ lv S (b :: c) ∧
    (z, e.2.2.id, e.2.2.pub) ∈ (reads (S.c.lim a.B)).secs y ∧ idsX (S.c.lim a.B) (z, e.2.2.id, e.2.2.pub) = e.2.2.rows S := by
  have L := (lane_base ti lo gd g l).1; refine ⟨(run_lim L.2 L.1).1, fun e m z u => ?_⟩; have m := mem_evs.1 m; obtain ⟨y, _, p, -, -, q, -⟩ := tx_sec ti (g.suf m.1); have s := p ▸ lv_suf m.1; have n := s.subset mem_cons_self
  have sc : (reads (S.c.lim a.B)).secs y = (reads S.c).secs y := congrArg (_ ++ ·) (map_congr_left fun x u =>
    congrArg (fun d : Option Nat => (x, S.c.dn (d.getD 0), (0 : Int))) (sec_lim (sec_sub L.2 L.1 n (mem_append_right _ (mem_map_of_mem u)))).1)
  exact ⟨y, s, sc ▸ q _ m.2 z u, (sec_lim (sec_sub L.2 L.1 n (q _ m.2 z u))).2.2.2.trans (by simp [Tx.rows, Option.mem_def.1 u])⟩
end LedgerRules.HushGames.OnceLinks
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe List
variable {cf : Conf} {X : Xt} {st : Bool}
def Pl.vb (p : Pl) : Int := (p.plan.map (toInt ·.q.hd.vbal)).getD 0
variable (cf X st) in
/-- the calls of each file's section, as it leaves -/
def leaveC (Y : Lst (linkK cf X st).prog) : OnceLinks.Cs := { B := Y.st.flatMap fun s => s.2.s.pend.flatMap fun q => let p : Pl := q.plan; p.sec.toList.flatMap fun x => cSec FixedLane.cz ((p.y, false, x), p.txid cf, p.vb) }
theorem leaveC_wf (Y) : (leaveC cf X st Y).Wf (setup cf X) := ⟨nofun, nofun, fun y m => Nat.lt_trans (Sm_flat (fun _ => Sm_flat fun _ => Sm_flat fun _ => sm_sec _) y m) (by decide), nofun⟩
theorem up_cz : Lane.Up FixedLane.cz.P := ⟨fun _ => id, fun {e mu k} h l => by
    simp only [Lane.hMu, Lane.muOf, Option.bind_eq_some_iff] at h; obtain ⟨_, -, _, -, _, -, _, -, h⟩ := h; cases (Option.ite_none_right_eq_some.1 h).2
    exact ⟨_, if_pos (by simp only [all_cons, all_nil, W4.toNat_lt, decide_true, Bool.and_true, Bool.true_and]; exact decide_eq_true l)⟩⟩
theorem kept_ln {g k} (c) : (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k c).length = c.length := by
  have a : ∀ c, (ConsentProgram.chOf (linkK cf X st) (readK cf X st) g c).length = c.length := fun c => by induction c with | nil => rfl | cons _ _ i => exact congrArg (· + 1) i
  unfold ConsentProgram.keptOf; split; swap; exact a c; have := congrArg length (thin_hd (k := k) (th := thin cf k) (ConsentProgram.chOf (linkK cf X st) (readK cf X st) g c)); rw [length_map, length_map, a] at this; exact this
theorem build_ents {cc o k l x i pl co p} (h : buildPlan cf cc o k l x i pl co = some p) : p.ents = coinsOf i ∧ ∀ s ∈ p.sec, s.vin = Lane.vE p.ents ∧ s.memo = 0 := by
  simp only [buildPlan, Option.bind_eq_bind, Option.bind_eq_some_iff] at h; obtain ⟨a, -, _, -, h⟩ := h; split at h
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨_, -, rfl⟩ := h; exact ⟨rfl, by rintro _ ⟨⟩; exact ⟨rfl, rfl⟩⟩
  · simp only [Option.bind_eq_some_iff] at h; obtain ⟨b, hb, h⟩ := h
    have : ∀ s ∈ b.sec, s.vin = Lane.vE (coinsOf i) ∧ s.memo = 0 := by
      simp only [ask, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb; obtain ⟨_, -, _, -, rfl⟩ := hb; intro s m; dsimp only at m; split at m <;> cases m; exact ⟨rfl, rfl⟩
    split at h <;> simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h <;> obtain ⟨_, -, _, -, rfl⟩ := h <;> exact ⟨rfl, this⟩
variable {F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs} {sp} (t : FitH cf X F sp) (t' : FitP cf X F sp) {U : Univ (linkK cf X st).prog} {Y} (i : U.In Y) {a : OnceLinks.Cs}
  (s1 : (heldC cf X st F sp Y).Sub a) (s2 : (planC cf X st F sp Y).Sub a) (s4 : (leaveC cf X st Y).Sub a) (gd : OnceLinks.Good (setup cf X) a)
include t i s1 gd
theorem run_of {b c} (u : U.ch (b :: c)) : (laneBuilt cf.d.o (FixedLane.cz.lim a.B)).Run (OnceLinks.lv (setup cf X) (b :: c)) (OnceLinks.state (setup cf X) (b :: c)).2.1 ∧ ∀ e ∈ evs (N := netW cf X) (b :: c), ∀ z ∈ e.2.2.sec,
    ∃ y, y :: OnceLinks.lv (setup cf X) e.1 <:+ OnceLinks.lv (setup cf X) (b :: c) ∧ (z, e.2.2.id, e.2.2.pub) ∈ (TransparentLane.reads (FixedLane.cz.lim a.B)).secs y ∧ idsX (FixedLane.cz.lim a.B) (z, e.2.2.id, e.2.2.pub) = e.2.2.rows (setup cf X) := by
  obtain ⟨⟨_, _, v, o⟩, u'⟩ := u; obtain ⟨w, sg, d, -⟩ := OnceLinks.gd_of u' v o
  exact OnceLinks.lane_run t.tie t.lane gd d (s1.of_join (mem_flatMap.2 ⟨_, i.blk v, .head _⟩)).B
/-- the plan's coins are entries of a true chain -/
theorem ents_born {k p} (f : ConsentProgram.FndA (linkK cf X st) (readK cf X st) U k p) : (∀ s ∈ Pl.sec p, s.vin = Lane.vE (Pl.ents p) ∧ s.memo = 0) ∧ ∃ b c, U.ch (b :: c) ∧ ∀ e ∈ Pl.ents p,
    TransparentLane.Born (FixedLane.cz.lim a.B) (OnceLinks.lv (setup cf X) (b :: c)) e ∧ (W4.ofNat e.id).toNat = e.id ∧ ∀ u, ¬Tag cf.d.o a.D u (.ofNat e.id) := by
  obtain ⟨g, c, _, _, _, x, ins, _, _, h, u, b, -, f⟩ := f; have z := (law_ins b).2; obtain ⟨e, r⟩ := build_ents (build_sane (cf := cf.for _ _) b).1; refine ⟨r, ?_⟩
  obtain _ | ⟨b, c⟩ := c; (obtain ⟨_, m⟩ := exists_mem_of_ne_nil _ z; obtain ⟨_, ⟨⟩, -⟩ := f _ m); have H := has (g := g) t i s1 gd h u; have R := run_of t i s1 gd u
  refine ⟨b, c, u, fun n m => ?_⟩; rw [e] at m; obtain ⟨_ | ⟨j, _⟩, m', ⟨⟩⟩ := mem_filterMap.1 (mem_mergeSort.1 m); obtain ⟨_, q, r⟩ := f _ m'; obtain ⟨b', c', sf, rfl⟩ := mem_chG.1 (ch_eq _ ▸ q)
  replace r : _ ∈ scan cf k ((readK cf X st).blk g c' b') := r; by_cases y : (st && c'.length < g.born) = true; (rw [(blank (ks := k) (b := b') y).1] at r; cases r)
  have sh := H.shp sf y; rw [scan, sh.fd] at r
  have : n ∈ ((readK cf X st).blk g c' b').made := by
    rcases mem_append.1 r with r | r; (obtain ⟨_, -, r⟩ := mem_flatMap.1 r; obtain ⟨_, -, ⟨⟩⟩ := mem_map.1 r)
    unfold coins at r; split at r; cases r; obtain ⟨_, -, r⟩ := mem_flatMap.1 r; obtain ⟨_, r', ⟨⟩⟩ := mem_map.1 r; exact (mem_filter.1 r').1
  obtain ⟨v, v1, s, v2, w, v3, v4, rfl⟩ := (sh.made n).1 this
  have ev : (c', b', v) ∈ evs (N := netW cf X) (b :: c) := mem_evs.2 ⟨sf, v1⟩; obtain ⟨y, y1, y2, y3⟩ := R.2 _ ev s v2
  exact ⟨⟨y, _, y1, ((run_keep (c := FixedLane.cz.lim a.B) t.lane.on R.1).2.2 _ _ y1 _ y2).1, _, y2, rfl, by rw [y3, ← v4]; exact v3⟩,
    H.led.tag _ (mem_flatMap.2 ⟨_, ev, OnceLinks.c0_rows ▸ mem_map_of_mem (mem_filter.2 ⟨v3, by simp [isMint, v4]⟩)⟩)⟩
/-- a coin held in the View is an entry of the node -/
theorem held_ent {g k b c j} (h : U.host g k) (u : U.ch (b :: c)) (B : ConsentProgram.Born (readK cf X st) g k (b :: c)) (n : (W4.ofNat j).toNat = j ∧ ∀ u, ¬Tag cf.d.o a.D u (.ofNat j))
    (s : (viewOf (S := ((linkK cf X st).env g).sys) k (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k (b :: c))).has (coinW j) = true) : j ∈ (OnceLinks.state (setup cf X) (b :: c)).2.1.U.map (·.id) := by
  obtain ⟨e, q, r⟩ := any_eq_true.1 s; have H := has (g := g) t i s1 gd h u; have R := run_of t i s1 gd u; rw [HostCore.View.held, kept_box t gd H] at q
  obtain ⟨_, _, w, w0, ⟨d, dn, -, w1, -⟩, w2, w3⟩ := (vtie t gd.ncL H).held1 B q; rw [getElem?_map, dn] at w0; cases w0; have r := w1.trans (of_decide_eq_true r)
  rcases OnceLinks.fnd_cases w2 with ⟨_, q1, _, q2, rfl⟩ | ⟨j', q0, q1, -, q2⟩
  · exact (n.2 _ ((show Note.cm _ _ = _ from r) ▸ (OnceLinks.raw_ok t.lane.num.2 H.led (H.kc _ (mem_of_getElem? dn)) q1 (OnceLinks.nt_raw q2)).2.2.1)).elim
  obtain rfl : j = j' := by rw [← n.1, ← show _ = W4.ofNat j from r, q1, (H.led.tag _ (OnceLinks.coin_in q2)).1]
  refine ((run_keep (c := FixedLane.cz.lim a.B) t.lane.on R.1).1 j ?_).resolve_right fun ⟨x, p, q⟩ => ?_
  · obtain ⟨v, p, m, m1, m2, m3⟩ := q2; obtain ⟨s, s1, -⟩ := mem_flatMap.1 m1; obtain ⟨y, y1, y2, y3⟩ := R.2 v p s (Option.mem_toList.1 s1); exact ⟨_, mem_flatMap.2 ⟨y, y1.subset mem_cons_self, y2⟩, m, y3 ▸ m1, (OnceLinks.coin_own m2).1, m3⟩
  · obtain ⟨v, v1, -, v2⟩ := H.led.sec x p; have := w3 v v1; rw [q0] at this; exact Bool.eq_false_iff.1 this (contains_iff_mem.2 (v2 ▸ q))
include t' s2
/-- a bundle with no section -/
theorem nosec_ok {b c m} {f : Nat} (u : U.ch (b :: c)) (tn : f ≤ pooled (OnceLinks.lv (setup cf X) (b :: c))) : (admitF FixedLane.prim FixedLane.cz (OnceLinks.state (setup cf X) (b :: c)).2.1 (some ⟨m, .z, 0, 0, f⟩) none []).isSome = true := by
  have K := (clean t' s2 gd).lk; have := dec_at (H := FixedLane.prim.H) (v0 := FixedLane.prim.v0) (z := []) (Codec.length_toLE 4 (OnceLinks.state (setup cf X) (b :: c)).2.1.ht ▸ Codec.ofLE_lt _ : _ < 256 ^ 4) nofun (.inl rfl)
  unfold admitF; dsimp only [Option.toList]; rw [enc_ht, if_pos]; simp only [admit, beq_self_eq_true, Bool.and_self, if_true]; exact (plain (c := FixedLane.cz) (m := m) t'.lane.on K.nc t'.lane.h t'.lane.num.1 (run_of t i s1 gd u).1 tn :)
  rw [show FixedLane.cz.dec _ = _ from this.1]; exact this.2.trans (by decide)
omit t i s1 gd s2 in
theorem good_ls {o k p rd d g} (h : good cf o k p rd d g = true) : ∀ s ∈ g.ls, ∀ x ∈ p.sec, ∃ m, laneMsg FixedLane.cz p.y x (p.txid cf) p.vb s.1.2 = some m ∧ o.lok (.ofNat s.1.1, .ofNat m) = true := fun s m x u => by
  obtain ⟨k, -, h⟩ := (Option.any_eq_true ..).1 h; simp only [Bool.and_eq_true, beq_iff_eq, all_eq_true, Option.any_eq_true, Option.mem_def.1 u, Option.bind_some] at h; obtain ⟨v, p1, -, p2⟩ := h.2 s m
  obtain ⟨_, -, e⟩ := mem_map.1 (h.1.2 ▸ mem_map_of_mem (f := fun x : (Nat × Nat) × ByteArray => x.1) m); refine ⟨v, Eq.trans ?_ p1, by rw [← e]; exact p2⟩
  unfold Pl.txid Pl.vb txOf; rw [u]; cases p.plan; rfl
  exact congrArg (laneMsg _ _ _ · _ _) (show ChainCircuits.Hd.m _ (cf.d.sel false).P _ = _ by simp only [parOf, Hd.m, uN_on (t'.fit.ok _).on, u_on (t'.fit.ok _).on];  rfl)
include s4
theorem sec_ok {B g k b c an f sg fee} {q : (env cf st).Q} (h : U.host g k) (u : U.ch (b :: c)) (Bn : ConsentProgram.Born (readK cf X st) g k (b :: c)) (pl : U.plan k q.plan) (fa : ConsentProgram.FndA (linkK cf X st) (readK cf X st) U k q.plan)
    (du : (viewOf (S := ((linkK cf X st).env g).sys) k (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k (b :: c))).due q = true) (my : Pl.may cf q.plan q.first (b :: c).length an = true)
    (pv : ConsentProgram.Prv (linkK cf X st) (readK cf X st) U k q.plan sg fee an f) (sd : ConsentProgram.Sgd (linkK cf X st) U B k q.plan sg) {y} (fy : y ∈ Fm.sec f) : let s := (OnceLinks.state (setup cf X) (b :: c)).2.1; let m := Pl.txid cf q.plan
    y.ins.map (·.id) ⊆ s.U.map (·.id) ∧ ∀ n : Nat, (y.ins = [] → m ∉ mined (N := netW cf X) (b :: c)) → Pl.vb q.plan + n ≤ pooled (OnceLinks.lv (setup cf X) (b :: c)) →
      (∀ e, admitF FixedLane.prim FixedLane.cz s e (some y) [] = admit FixedLane.cz s e (some y)) ∧ (Lane.apply FixedLane.cz.P s (y.tx FixedLane.cz s.ht m (Pl.vb q.plan) n)).isSome = true ∧
      ∀ z ∈ OnceLinks.laneSigs (setup cf X) (y.tx FixedLane.cz s.ht m (Pl.vb q.plan) 0), B z := by
  intro s m; have K := (clean t' s2 gd).lk; have R := (run_of t i s1 gd u).1; have H := has (g := g) t i s1 gd h u; have nd := (fnd_ins t t' i s1 s2 gd fa).1
  obtain ⟨ve, _, _, u0, bo⟩ := ents_born t i s1 gd fa; obtain ⟨g1, _, _, -, -, pv⟩ := pv; have rl := (Option.filter_eq_some_iff.1 pv).2; obtain ⟨ak, -, sl, -⟩ := prove_inv (cf := cf.for _ _) pv
  obtain ⟨x, hx, sl⟩ : ∃ x ∈ Pl.sec q.plan, signedL (cf.for g1.grp g1.born) ak q.plan sg x = some y := by
    rw [fy] at sl; cases e : Pl.sec q.plan <;> rw [e] at sl; cases sl; obtain ⟨_, v, ⟨⟩⟩ := Option.map_eq_some_iff.1 sl; exact ⟨_, rfl, v⟩
  have kx : cSec FixedLane.cz ((Pl.y q.plan, false, x), m, Pl.vb q.plan) ⊆ a.B := fun _ w => by
    obtain ⟨_, _, v, -, ⟨q', m', e⟩, -⟩ := pl; exact s4.B (mem_flatMap.2 ⟨_, i.st v, mem_flatMap.2 ⟨q', m', by rw [e]; exact mem_flatMap.2 ⟨x, Option.mem_toList.2 hx, w⟩⟩⟩)
  obtain ⟨-, e1, e2, e3, -⟩ := signed_spec sl; obtain ⟨ey, fl⟩ := Option.filter_eq_some_iff.1 sl; replace ey := (Option.some.inj ey).symm
  simp only [Bool.and_eq_true, all_eq_true, Bool.not_eq_true', isEmpty_eq_false_iff] at fl; obtain ⟨-, ev, mk⟩ := fl; obtain ⟨_, mk⟩ := Option.isSome_iff_exists.1 mk
  have y0 : y.memo = 0 := by rw [ey]; rfl
  have cg := sec_congr (c := FixedLane.cz) (x := y) (z := x) ⟨by rw [(ve x hx).1, ey]; rfl, e3, y0.trans (ve x hx).2.symm, e1, e2⟩ (Pl.y q.plan) m (Pl.vb q.plan)
  have sh : ∀ j ∈ y.ins, ∃ e ∈ Pl.ents q.plan, e.id = j.id ∧
      ∀ r ∈ j.tris, ∃ w ∈ sg, ∃ v ∈ Sg.ls w.2, v.1 = (r.key, lw FixedLane.prim j.leaf) := fun j mj => by
    have ev := ev j mj; rw [ey] at mj; obtain ⟨_, j1, rfl⟩ := mem_map.1 mj; obtain ⟨e, j2, rfl⟩ := mem_map.1 j1
    refine ⟨e, j2, rfl, fun r v => ?_⟩; have ev := ev r v; obtain ⟨r0, v0, rfl⟩ := mem_map.1 v
    have : r0.ev = [] := by obtain ⟨_, -, rfl⟩ := mem_map.1 v0; rfl
    simp only [this] at ev ⊢; generalize lk : lookup (α := Nat × Nat) _ (flatMap _ sg) = o at ev; cases o; exact absurd rfl ev
    obtain ⟨w, w1, w2⟩ := mem_flatMap.1 (look lk); obtain ⟨v, v1, v2⟩ := mem_map.1 w2; exact ⟨w, w1, v, v1, congrArg (·.1) v2⟩
  have pi : (x.ins.map (·.id)).map coinW <+ Pl.ins cf q.plan := by rw [Pl.ins, hx, map_map]; exact (sublist_append_left ..).trans (sublist_append_right ..)
  replace du := Bool.and_eq_true_iff.1 du
  have sub : y.ins.map (·.id) ⊆ s.U.map (·.id) := forall_mem_map.2 fun j mj => let ⟨e, p, r, _⟩ := sh j mj
    held_ent t i s1 gd h u Bn (r ▸ (bo e p).2) (all_eq_true.1 du.1 _ (pi.subset (mem_map_of_mem (e1 ▸ mem_map_of_mem mj))))
  refine ⟨sub, fun n nm tn => ?_⟩; have ht : s.ht = (b :: c).length + 1 := (run_ht (c := FixedLane.cz.lim a.B) t.lane.on R).trans (by rw [OnceLinks.lv_lenV]; exact Nat.add_comm ..)
  have lv : (b :: c).length < x.exp := by
    have := mt (void_spec ..).2 (Bool.eq_false_iff.1 ((Bool.not_eq_true' _).mp du.2)); simp only [not_or, Bool.not_eq_false] at this; have := this.2.2.2.2
    rw [show length _ = (b :: c).length from kept_ln _] at this; simp only [Pl.lives, Option.mem_def.1 hx, Bool.and_eq_true, Option.all_some, decide_eq_true_eq] at this; exact this.2
  simp only [Pl.may, Option.mem_def.1 hx, Option.isNone_some, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← ht] at my
  simp only [relay, Option.mem_def.1 fy, Option.all_some, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, beq_iff_eq] at rl; obtain ⟨-, ⟨⟨⟨-, r1⟩, -⟩, r2⟩, r3⟩ := rl
  obtain ⟨ap, -⟩ := TransparentLane.move (c := FixedLane.cz) (f := n) t.lane.on K.nc up_cz R (run_of t i s1 gd u0).1 (fun e p => (bo e p).1) (cg.1 ▸ kx) mk (e1 ▸ (pi.nodup nd).of_map _) sub
    ⟨my.1.1.2.1, show s.ht ≤ _ by omega, my.1.1.2.2⟩ (by omega) tn (fun l e => by obtain ⟨p, -, e⟩ := lim_val t'.lane e; exact gd.ncL.nz _ p (by rw [← W4.ofNat_toNat (Prim.H ..)]; exact (congrArg W4.ofNat e.symm).trans t'.z.symm))
    fun e w p r => let ⟨v, v1, v2, _⟩ := H.led.sec w p; have v1 := mem_evs.1 v1; nm e (mem_flatMap.2 ⟨_, v1.1.subset mem_cons_self, mem_map.2 ⟨_, v1.2, v2.trans (by rw [← W4.ofNat_toNat w.2.1, show w.2.1.toNat = _ from r]; exact W4.ofNat_toNat _)⟩⟩)
  refine ⟨fun e => ?_, ap, fun z mz => ?_⟩
  · have lt : y.exp < 256 ^ 4 := by
      obtain ⟨_, r, e⟩ := r2; obtain ⟨⟨_, _⟩, r', rfl⟩ := Option.map_eq_some_iff.1 r; exact Codec.le_ok.1 ((Codec.list_ok.1 (wireM.enc_parse (Option.filter_eq_some_iff.1 r').1).1.1.1.2.1).2 y (e ▸ mem_cons_self :)).1.2.1
    have := dec_at (H := FixedLane.prim.H) (v0 := FixedLane.prim.v0) (y := s.ht) (by omega) (forall_mem_singleton.2 y0) (.inr r2); refine if_pos ?_; dsimp only [Option.toList]
    rw [show FixedLane.cz.dec _ = _ from this.1, this.2, r3]; rfl
  obtain ⟨j, mj, mz⟩ := mem_flatMap.1 mz; obtain ⟨v, gz, mz⟩ := mem_flatMap.1 mz; obtain ⟨r, mr, rfl⟩ := mem_map.1 mz; replace mr := (mem_filter.1 mr).1
  obtain ⟨-, -, -, w⟩ := sh j mj; obtain ⟨w, w1, z, z1, z2⟩ := w r mr; obtain ⟨eg, sg', _, _, _, _, _, _, b1, b2, -⟩ := sd.2.2 w w1; obtain ⟨v', g1, g2⟩ := good_ls t' b2 z z1 x hx; rw [z2] at g1 g2
  suffices v = v' from b1 _ (by subst this; revert g2; show Ora.lok (oraK ..) _ = true → _; unfold oraK; cases eg.lie <;> exact contains_iff_mem.1)
  simp only [laneMsg, Option.bind_eq_some_iff] at g1; obtain ⟨_, -, _, -, mu, hm, g1⟩ := g1; replace hm : Lane.hMu FixedLane.cz.P (y.tx FixedLane.cz (Pl.y q.plan) m (Pl.vb q.plan) 0).eff = _ := cg.2 ▸ hm
  obtain ⟨mu', hm', gz⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 gz); obtain ⟨la, hl, gz⟩ := Option.bind_eq_some_iff.1 gz
  obtain rfl : mu = mu' := Option.some.inj (hm.symm.trans (Eq.trans (by simp only [Lane.Tx.eff, Sec.tx, Sec.ctx, show FixedLane.cz.branch _ = FixedLane.cz.branch _ from my.1.1.2.2]) hm'))
  suffices la = _ from Option.some.inj (gz.symm.trans (this ▸ g1))
  exact (Option.some.inj (Option.ite_none_right_eq_some.1 hl).2).symm
omit t' s2 s4 in
theorem pooled_eq {b c} (u : U.ch (b :: c)) : let ch := OnceLinks.chOf (setup cf X) (b :: c); pooled (OnceLinks.lv (setup cf X) (b :: c)) = counter ch ∧ 0 ≤ counter ch ∧
    ∀ z ∈ Safe.bodies (ch.map (·.1)), z.coin ≠ 0 → z.coin ∉ (OnceLinks.state (setup cf X) (b :: c)).2.1.U.map (·.id) := by
  have R := (run_of t i s1 gd u).1; obtain ⟨⟨_, _, v, o⟩, u'⟩ := u; obtain ⟨w, sg, d, -⟩ := OnceLinks.gd_of u' v o; have l := (s1.of_join (mem_flatMap.2 ⟨_, i.blk v, .head _⟩)).B
  have L := OnceLinks.lane_base t.tie t.lane gd d l; have n := (OnceLinks.lane (Sh := []) t.tie t.lane.1 d l (nil_subset _) gd.ncL).1.run.2
  obtain ⟨p, -, _, I, s⟩ := laneBuilt_paid (c := FixedLane.cz.lim a.B) t.lane.on L.2.1 R (suffix_refl _); have f := lblks_facts n p.tie
  refine ⟨f.2, (paid_fresh n p).2, fun z m e k => I.dis _ k (s _ (.inl (f.1.1.subset (mem_filter.2 ⟨?_, bne_iff_ne.2 e⟩))))⟩
  simp only [Safe.bodies, mem_flatMap, mem_map, mem_reverse] at m ⊢; obtain ⟨_, ⟨y, y1, rfl⟩, x, y2, rfl⟩ := m; exact ⟨y, y1, x, y2, rfl⟩
/-- the lane admits the head of a pool plan's bundle -/
theorem adm {B g k b c an f sg fee} {q : (env cf st).Q} (h : U.host g k) (u : U.ch (b :: c)) (Bn : ConsentProgram.Born (readK cf X st) g k (b :: c)) (pl : U.plan k q.plan) (fa : ConsentProgram.FndA (linkK cf X st) (readK cf X st) U k q.plan)
    (du : (viewOf (S := ((linkK cf X st).env g).sys) k (ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k (b :: c))).due q = true) (my : Pl.may cf q.plan q.first (b :: c).length an = true)
    (pv : ConsentProgram.Prv (linkK cf X st) (readK cf X st) U k q.plan sg fee an f) (sd : ConsentProgram.Sgd (linkK cf X st) U B k q.plan sg) {y} (hy : y ∈ Pl.plan q.plan) {x : Body W} (e : x.toHd = y.q.hd) :
    let S := setup cf X; let s := (OnceLinks.state S (b :: c)).2.1; let ch := OnceLinks.chOf S (b :: c); let m := Pl.txid cf q.plan
    (x.coin = 0 ∨ ∀ z ∈ Safe.bodies (ch.map (·.1)), z.coin ≠ x.coin) ∧ (m ∉ mined (N := netW cf X) (b :: c) → toInt x.vbal + x.fee.toNat ≤ counter ch →
      (admitF S.net S.c s (some ⟨m, x.lane, x.coin, toInt x.vbal, x.fee.toNat⟩) (Fm.sec f) []).isSome = true ∧ ∀ z ∈ Fm.sec f, ∀ v ∈ OnceLinks.laneSigs S (z.tx S.c s.ht m (toInt x.vbal) 0), B v) := by
  intro S s ch m; have so := @sec_ok _ _ _ _ _ _ t t' _ _ i _ s1 s2 s4 gd _ _ _ _ _ _ _ _ _ _ h u Bn pl fa du my pv sd; obtain ⟨p1, -, p2⟩ := pooled_eq t i s1 gd u
  rw [show Pl.vb q.plan = toInt x.vbal by rw [Pl.vb, hy, e]; rfl, p1] at so; obtain ⟨_, _, _, -, -, pv⟩ := pv; obtain ⟨ak, -, sl, -⟩ := prove_inv (cf := cf.for _ _) pv
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, bd, -⟩ := fa; obtain ⟨-, -, -, -, _, -, ⟨-, z, -⟩ | ⟨-, _, _, _, -, z1, -, -, -, -, _, -, z, sh⟩⟩ := build_act (build_sane (cf := cf.for _ _) bd).1 <;> cases hy.symm.trans z
  simp only [Bq.shows, Bool.and_eq_true, beq_iff_eq] at sh; have su := sh.1.1.2.1.1.2; rw [← e, ← z1] at su; clear sh
  cases ps : Pl.sec q.plan <;> rw [ps] at su sl <;> replace su := (Option.ite_none_right_eq_some.1 su).1 <;> simp only [Bool.and_eq_true, beq_iff_eq] at su
  · rw [← Option.some.inj sl, su.1.2, su.2, su.1.1.trans t'.z]; exact ⟨.inl rfl, fun _ tn => ⟨nosec_ok t t' i s1 s2 gd u (by rw [p1]; exact Int.le_trans (Int.le_of_eq (Int.zero_add _).symm) tn), nofun⟩⟩
  obtain ⟨w, v, fy⟩ := Option.map_eq_some_iff.1 sl; obtain ⟨a1, a2⟩ := so fy.symm; obtain ⟨e1, e2, -⟩ := signed_spec v; have co : x.coin = (w.ins.map (·.id)).headD 0 := su.1.2.trans (e2 ▸ rfl)
  refine ⟨Decidable.or_iff_not_imp_left.2 fun n z mz r => p2 z mz (r ▸ n) (a1 ?_), fun nm tn => ?_⟩
  · rw [r]; rw [co] at n ⊢; cases o : w.ins.map (·.id) <;> rw [o] at n; exact absurd rfl n; exact mem_cons_self
  · obtain ⟨c1, c2, c3⟩ := a2 _ (fun _ => nm) tn; rw [← fy]; refine ⟨?_, fun _ o => Option.some.inj o ▸ c3⟩
    erw [c1]; simp only [admit]; rw [if_pos (beq_iff_eq.2 (Prod.ext (su.1.1.trans e1.symm) co))]; exact c2
/-- LawV for lane payments; nil: the pool takes an empty pack -/
theorem lawV_lane {G} (nil : ∀ b c, U.ch (b :: c) → let S := setup cf X; (ChainCircuits.apply S.o (OnceLinks.br S (b :: c).length).par (OnceLinks.hs S (b :: c).length) (OnceLinks.state S (b :: c)).1 [[]]).toBool = true) :
    ConsentProgram.LawV (linkK cf X st) (readK cf X st) U G (Pl.plan · = none) := fun {B g k c w an f sg fee pv q} z h _ u Bn pl fa _ du my _ _ ac p sd is _ _ => by
  obtain _ | ⟨b, c⟩ := c; cases ac; have so := @sec_ok _ _ _ _ _ _ t t' _ _ i _ s1 s2 s4 gd _ _ _ _ _ _ _ _ _ _ h u Bn pl fa du my p sd; obtain ⟨p1, p2, -⟩ := pooled_eq t i s1 gd u
  rw [show Pl.vb q.plan = 0 by rw [Pl.vb, z]; rfl, p1] at so; obtain ⟨_, _, _, -, -, p⟩ := p; have rl := (Option.filter_eq_some_iff.1 p).2; obtain ⟨_, -, -, ⟨-, pk⟩ | ⟨_, _, _, _, _, e, -⟩⟩ := prove_inv (cf := cf.for _ _) p
  swap; cases z.symm.trans e
  obtain ⟨f1, -, ⟨_, e, -⟩ | ⟨-, x, y, rfl, fy, e, tx⟩⟩ := form_wire (cf := cf.for _ _) p is; cases z.symm.trans e; cases eq_of_beq e; obtain ⟨v, v1, -, v2, -⟩ := f1 x fy
  obtain ⟨_, v3, v4⟩ := (firm t' i s2 gd pl).free z; cases v1.symm.trans v3; have ne : x.ins ≠ [] := fun e => v4 (v2.symm.trans (congrArg (map _) e))
  obtain ⟨c1, c2, c3⟩ := (so fy).2 0 (absurd · ne) p2; rw [← show dig x = Pl.txid cf q.plan from tx] at c2 c3
  simp only [relay, pk, fy, Option.all_some, Bool.and_eq_true] at rl
  refine ⟨⟨_, Option.bind_eq_some_iff.2 ⟨(), if_pos ?_, Option.bind_eq_some_iff.2 ⟨[], by simp [OnceLinks.proved, formK, Pack.facts], rfl⟩⟩, fun s m => .inl (c3 s ((mem_append.1 (show s ∈ _ ++ [] from m)).resolve_right nofun))⟩, .of_eq ?_⟩
  · simp only [Bool.and_eq_true]; refine ⟨⟨⟨⟨⟨⟨nil b c u, ?_⟩, rfl⟩, rl.1.1.1⟩, rl.1.1.2⟩, rfl⟩, by simp only [formK, Option.all_some, Bool.and_eq_true]; exact rl.2.1.1⟩
    erw [c1]; simp only [admit, formK, Option.toList, Blk.heads, flatten_cons, flatten_nil, append_nil, map_nil, head?_nil]; rw [if_neg (by simpa using ne)]; exact c2
  · show (map _ x.ins ++ []).map _ = (Pl.ins cf q.plan).map id; rw [Pl.ins, z, v1, show map _ x.ins = _ from v2]; simp [ids, coinW]
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.adm
#print axioms WalletNet.PlanLaws.lawV_lane
