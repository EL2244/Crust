import WalletProgram.KeyScanFacts
import LedgerRules.PoolAcceptance
/-! A form with true facts, on an anchor of the chain, whose inputs are unspent, passes the pool's rules. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe LedgerRules.Safe.Fam LedgerRules.Safe.StandaloneCircuits
variable (S : Setup) (F : Fam S.o S.b0.par S.Hs) (sp : Nat → Bool)
def formCs (n : Nat) (f : Form) : Cs := { D := f.y.toList.flatMap (hdC S.o ·.1.toHd) ++ (used S n f.tb).flatMap (witC (F.N n).sc.core), D2 := ((used S n f.tb).flatMap (slotC (F.N n).sc)).filter (wfb S) }
def bare : Wit W4 → Wit W4 | .s w => .s { w with auth := [] } | w => w
variable {S F sp} {w sg} {a : Cs} (ti : Tie S F sp)
include ti
theorem formCs_wf (n f) : (formCs S F n f).Wf S := wf_of ti (Tg_app.2 ⟨Tg_flat fun _ => hdC_tg _, Tg_flat fun _ => witC_tg (ti.tg _) _⟩) (fun _ m => by simpa [wfb] using (mem_filter.1 m).2) nofun rfl
theorem rel_box {n f v l} (h : rel S n f v = some l) : (R S.o (F.at' n) (upH S.Hs (F.h n)) ChainCircuits.box f (bare v)).isSome := by
  obtain ⟨-, rr, -, e⟩ := ti.rel n; rw [e] at h
  have s {A x u l} (h : R S.o (F.at' n) (upH S.Hs (F.h n)) A (.s x) (.s u) = some l) : (R S.o (F.at' n) (upH S.Hs (F.h n)) ChainCircuits.box (.s x) (bare (.s u))).isSome := by
    simp only [R, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq] at h; have x := S_ok (F.ok n).on h.1.2; exact R_box h.1.1.1 rfl ⟨x.opn, x.rng, rfl⟩
  split at h <;> cases f <;> cases v <;> first | exact s h | exact s (RS_s.1 h).1 | exact Option.isSome_of_eq_some h | cases h
theorem bodies_mem {t} : ∀ {c}, Gd S w sg c → t ∈ Safe.bodies ((chOf S c).map (·.1)) → t ∈ c.flatMap (bodies S)
  | [], _, m => m | _ :: _, g, m => by obtain ⟨_, p, q⟩ := bodies_eq ti g; rw [p, bc, ← q] at m; exact mem_append.2 ((mem_append.1 m).symm.imp_right (bodies_mem g.2))
theorem anc_known {c x r} (g : Gd S w sg c) (s : x :: r <:+ c) : ∃ A, (archS S.o S.b0.par S.Hs F.sch ((chOf S c).map (mb S.o))).ancs[r.length + 1]? = some A ∧ A.word S.o S.b0.par = x.1.anc := by
  have g' := g.suf s; have h := (acc ti g').split.1.toNode.split.1; have sc := h.spec F.sch_ok S.b0.par S.Hs; obtain ⟨p, e⟩ := ch_suf (S := S) s
  obtain ⟨_, -, _, pf⟩ := ChainS.suffix (l := p.map (mb S.o)) (by rw [← map_append, e]; exact (acc ti g).split.1.toNode.split.1); rw [← map_append, e] at pf
  obtain ⟨-, y, nx, -⟩ := ok_inv g'.1; have hd := congrArg (·.1) (((checkBlock_ok ..).1 ((withLane_ok ..).1 (opt_ok nx)).1).2); have st : (state S (x :: r)).1 = y.1.1 := by simp [state, nx]
  have ln := sc.anc.len; simp only [viewsM, length_map, length_reverse, chOf_len, length_cons] at ln; have n := st_n ti g'
  generalize (archS S.o S.b0.par S.Hs F.sch ((chOf S (x :: r)).map (mb S.o))).ancs = as at *; obtain ⟨l, A, rfl⟩ := (eq_nil_or_concat as).resolve_left (by rintro rfl; cases ln)
  simp only [concat_eq_append, length_append, length_singleton, Nat.add_right_cancel_iff] at *; have k : (l ++ [A])[r.length + 1]? = some A := by simp [← ln]
  refine ⟨A, by rw [← pf, getElem?_append_left (by simp [ln]), k], ?_⟩; rw [← hd, header, ← st, sc.ancs, filter_append, filter_cons_of_pos]; simp
  have := (F.N 0).exp; rw [(sc.anc.opn _ _ k).1, n, decide_eq_true_eq]; have u := this.2 (S.b0.par.x (r.length + 1)); have v : _ + S.b0.par.lag < S.b0.par.E := this.1
  have := Nat.lt_mul_div_succ (r.length + 1 - 1 - S.b0.par.lag) (show 0 < S.b0.par.E by omega); replace u : S.Hs.exp _ + _ + 1 = _ * S.b0.par.E := u
  show _ ≤ S.Hs.exp (S.b0.par.x _); unfold ChainCircuits.Par.x at *; rw [Nat.add_mul] at u; rw [Nat.mul_add, Nat.mul_comm] at this; simp only [length_cons]; omega
variable {b c} (lo : LaneOk S) (gd : Good S a) (g : Gd S w sg (b :: c)) (ls : Lis S F sp w a.D a.D2 (b :: c)) (l : blkL S (b :: c) ⊆ a.B)
  (law : Law S.o (F.at' (b :: c).length) (upH S.Hs (F.h (b :: c).length))) (room : (b :: c).length + 1 < 2 ^ S.b0.par.dH)
include lo gd g ls l law room
theorem pool_nil : (apply S.o (br S (b :: c).length).par (hs S (b :: c).length) (state S (b :: c)).1 [[]]).toBool = true := by
  obtain ⟨nc, cx0, Z, zb, H, -⟩ := wit_imp (B := fun _ => True) (fun _ _ => trivial) (ground (Sh := []) ti g gd.nc gd.nc2 ls lo.1 l (nil_subset _) gd.ncL).w; rw [← chOf_len (S := S)] at law room ⊢
  obtain ⟨⟨_, e⟩, -⟩ := block_pool (F := (mix S F sp).split _ nc) (b := [[]]) (ms := []) cx0 (acc ti g).split.1.toNode.split.1 H zb law (wbOf S.o S.b0.par (fun _ => none) ·.1 .z 0 0) nofun .nil room (Nat.zero_le _) rfl
  rw [ti.par]; exact congrArg Except.toBool e
theorem pool_takes {f : Form} {y s x r au q ks} (fy : f.y = some y) (fc : (formCs S F (b :: c).length f).Sub a) (vt : (F.at' (b :: c).length).vt.on = false) (pr : proved S (b :: c).length f.tb [y] = some s)
    (tb : ∀ z ∈ f.tb, z.1 ∈ y.1.facts S.o (F.at' (b :: c).length) y.2.2 ∧ f.tb.lookup z.1 = some z.2) (ck : ∀ k ∈ St.cks (F.at' (b :: c).length) (fun _ => 0) (⟨0, [], [], [y.2], (), []⟩ : St W4 Unit) y, k.2 = true)
    (fit : y.1.leaves.length ≤ (F.at' (b :: c).length).room) (ex : y.1.till = 0 ∨ (b :: c).length ≤ y.1.till.toNat) (age : (b :: c).length ≤ S.Hs.exp y.1.x.toNat) (sf : x :: r <:+ b :: c) (an : y.2 = (r.length + 1, x.1.anc))
    (dv : Dev S.o S.b0.par a.D au q ks) (hd : q.hd = y.1.toHd) (wh : q.lo = 0 ∧ q.cells.length = q.hd.As.length)
    (un : ∀ n ∈ q.acts true, ∃ k : PK W4, openC S.o k n ⊆ a.D ∧ n.pk = k.pk S.o S.b0.par ∧ ∀ t ∈ (b :: c).flatMap (bodies S), shows S (k.mkk S.o S.b0.par n) t = false) (coin : y.1.coin = 0 ∨ ∀ t ∈ Safe.bodies ((chOf S (b :: c)).map (·.1)), t.coin ≠ y.1.coin) :
    (apply S.o (br S (b :: c).length).par (hs S (b :: c).length) (state S (b :: c)).1 [[y]]).toBool = true ∧ (toInt y.1.vbal + y.1.fee.toNat ≤ counter (chOf S (b :: c)) ∧ ∀ t ∈ Safe.bodies ((chOf S (b :: c)).map (·.1)), q.hd ≠ t.toHd) ∧
    ∀ i, i ∈ (f.pos.filter (·.2.2.sp)).map (fun q => q.2.2.cm (val S.o) S.b0.par q.2.1) ↔ i ∈ (q.acts true).map (·.cm S.o) := by
  obtain ⟨nc, cx0, Z, zb, H, -⟩ := wit_imp (B := fun _ => True) (fun _ _ => trivial) (ground (Sh := []) ti g gd.nc gd.nc2 ls lo.1 l (nil_subset _) gd.ncL).w
  have h := (acc ti g).split.1.toNode.split.1; have kn := anc_known ti g sf; have le := sf.length_le; have c1 := (clears ti g ls (suffix_refl _)).1; have bm t := bodies_mem (t := t) ti g
  rw [← chOf_len (S := S) (b :: c)] at law room fc vt pr tb ck fit ex age le ⊢; generalize chOf S (b :: c) = ch at *; let G := (mix S F sp).split _ nc; let lk : Look W4 := fun t => (f.tb.lookup t).map bare
  have cn : Cx S.o (F.at' ch.length) a.D := cx (F := F) cx0 _; obtain ⟨-, a2, a3⟩ := h.arch; have sc := h.spec F.sch_ok (F.at' ch.length) (upH S.Hs (F.h ch.length)); have ln : (viewsM S.o S.b0.par (ch.map (mb S.o))).length = ch.length := by simp [viewsM]
  have wd : ∀ t ∈ y.1.facts S.o (F.at' ch.length) y.2.2, Wd (G.Au ch.length) (G.N ch.length) (fun _ => True) a.D lk t := fun t m => by
    unfold proved at pr; split at pr; cases pr; obtain ⟨_, p, -⟩ := Option.map_eq_some_iff.1 pr; rw [ti.par] at p; obtain ⟨_, -, p⟩ := mapM_mem p t (mem_append_left _ m); obtain ⟨v, p, u⟩ := Option.bind_eq_some_iff.1 p
    have i : (t, v) ∈ used S ch.length f.tb := mem_filter.2 ⟨by obtain ⟨_, _, e, -⟩ := lookup_eq_some_iff.1 p; rw [e]; simp, Option.isSome_of_eq_some u⟩; have j := rel_box ti u; obtain ⟨_, j'⟩ := Option.isSome_iff_exists.1 j
    have e1 N : slotC (o := S.o) (P := F.at' ch.length) (Hs := upH S.Hs (F.h ch.length)) N (t, bare v) = slotC N (t, v) ∧ witC N (t, bare v) = witC N (t, v) := by cases t <;> cases v <;> exact ⟨rfl, rfl⟩
    refine ⟨_, congrArg (Option.map bare) p, j, ?_, fun _ _ _ _ => trivial⟩
    rw [witC_split (N := F.N ch.length) (nc2 := nc) fun _ z => fc.D2 (mem_filter.2 ⟨mem_flatMap.2 ⟨_, i, (e1 _).1 ▸ z⟩, let ⟨_, _, _, _, p, q⟩ := slot_ok (y := (t, bare v)) (F.ok _) j' z; wfQuad_b (ti.r2 _ _ _ _ _ p _ q)⟩), (e1 _).2]
    exact fun _ z => fc.D (mem_append_right _ (mem_flatMap.2 ⟨_, i, z⟩))
  simp only [St.cks, forall_mem_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt] at ck
  have bo : BodyOk S.o (F.at' ch.length) (upH S.Hs (F.h ch.length)) (archS S.o S.b0.par S.Hs F.sch (ch.map (mb S.o))).ancs ch.length y :=
    ⟨⟨ck.1.1.1.1.1, ck.1.1.1.1.2, ck.1.1.1.2, ck.1.1.2⟩, ck.2.1, ck.2.2.1, ck.2.2.2.1, ex, ck.2.2.2.2.2.2.1, by rw [an]; exact kn, age, ck.1.2⟩
  obtain ⟨ok, ac⟩ := wb_ok (lv := leavesM (ch.map (mb S.o))) (id := 0) cn sc.anc (sc.n ▸ sc.room) (fun _ m => c1 (by simp only [clear1, clear, mem_append]; exact .inl (.inl (.inl (.inl m))))) (by simp only [viewsM, leavesM, map_map]; rfl) bo (by rw [an]; exact le)
    (fun _ m => fc.D (mem_append_left _ (by rw [fy]; exact mem_append_left _ m))) wd
  have iq := (cn.shown ok (cn.dev cx0 dv) hd).ins; rw [rng, wh.1, wh.2, hd, ← range_eq_range'] at iq; replace iq := iq.trans mv_ins.symm; generalize ez : wbOf _ _ lk _ _ _ _ = z at ok ac iq
  have rd : Ready (G.Au ch.length) (now G ch) (G.N ch.length) a.D (fun n => ∃ z ∈ Z, n ∈ (G.mv z).ins) (fun u => ∃ z ∈ Z, z.b.coin = u) y z := ⟨ez ▸ rfl, by erw [a2, ln]; exact ez ▸ rfl, fun _ ⟨_, _, v, _⟩ => Bool.false_ne_true (vt.symm.trans (isV_on v)), ok,
    by erw [a2, a3]; exact ac, by erw [a2, ln]; exact bo, fun n m ⟨z', mz, u⟩ => by
      obtain ⟨k, k1, k2, k3⟩ := un n (iq ▸ m); obtain ⟨t, mt, rfl⟩ := mem_map.1 u; obtain ⟨p, mp, -, e⟩ := H.spent_shows cx0 k1 k2 mz mt (note_cm (mem_filter.1 mt).2).symm
      obtain ⟨_, v, mp⟩ := mem_flatMap.1 mp; obtain ⟨_, v0, rfl⟩ := mem_map.1 v; obtain ⟨j, v', rfl⟩ := mem_map.1 (mem_reverse.1 v0); obtain ⟨d, md, mp⟩ := mem_flatMap.1 mp; obtain ⟨_, mq, rfl⟩ := mem_map.1 mp
      exact any_eq_false.1 (k3 d.1 (bm _ (mem_flatMap.2 ⟨_, mem_reverse.2 (mem_map_of_mem v'), mem_map_of_mem md⟩))) _ mq (by simpa using e),
    by rw [← ez]; exact coin.imp_right fun u ⟨t, m, e⟩ => u _ (zb ▸ mem_map_of_mem m) e⟩
  obtain ⟨⟨_, e⟩, -, pl⟩ := block_pool (F := G) (b := [[y]]) (ms := []) cx0 h H zb law (fun _ => z) (forall_mem_singleton.2 rd) (pairwise_singleton ..) room (by show _ ≤ (F.at' _).room; simpa [Blk.leaves] using fit) (by simp [Pack.one])
  refine ⟨by rw [ti.par]; exact congrArg Except.toBool e, ⟨?_, fun t m e => ?_⟩, fun i => ?_⟩
  · have := congrArg (map (·.2.2.toNat)) (mkM_eq (o := S.o) (P := S.b0.par) (ch := ch)).1; simp only [map_map, Function.comp_def] at this
    have p := pl [y] (.refl _); rw [pool, cast_sum' (fun m : Nat × Mk W4 => m.2.v.toNat), this] at p; simpa [counter] using p
  · obtain ⟨t, mt, rfl⟩ := mem_map.1 (zb ▸ m); obtain ⟨_, u, -⟩ := ok.m_share cn ok rfl; rcases mem_append.1 u with u | u
    · obtain ⟨p, u, -⟩ := mem_map.1 u; exact rd.free _ (mem_map_of_mem u) ⟨t, mt, ((cx cx0 t.t).shown (H.body t mt).1 ((cx cx0 t.t).dev cx0 dv) e).inz.subset (iq ▸ mem_map_of_mem u)⟩
    · exact rd.coin.elim (fun g => by simp [WB.us, g] at u) (· ⟨t, mt, rd.body ▸ congrArg Hd.coin (e.symm.trans hd)⟩)
  rw [iq]; subst ez
  simp only [WB.mv, WB.sps, WB.aps, WB.cell, map_map, mem_map, mem_filter, mem_flatMap, mem_filterMap, mem_range, Form.pos, fy, Option.any_some, Function.comp_def, Option.ite_none_right_eq_some, Option.some.injEq]
  refine ⟨fun ⟨p, ⟨⟨t, m, u⟩, v⟩, e⟩ => ?_, fun ⟨p, ⟨⟨k, lt, d, m, u, v⟩, sp⟩, e⟩ => ?_⟩
  · obtain ⟨m1, m2⟩ := tb t m; split at u; swap; cases u; split at u; swap; cases u; obtain ⟨d, u0, rfl⟩ := mem_map.1 u; obtain ⟨k, lt, m1⟩ := mem_flatMap.1 m1; have u := mem_filter.1 u0
    simp only [cn.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false, reduceCtorEq, Fact.v.injEq] at m1; subst m1
    have w := (fun {x ls u} (m : f.tb.lookup (.v x) = some (.v ls u)) => show vwOf S.o lk x = u by rw [vwOf, show lk _ = _ from congrArg (Option.map bare) m]; rfl) m2
    exact ⟨_, ⟨⟨k, mem_range.1 lt, d, by dsimp only [wbOf]; rw [w]; exact u.1, u.2, rfl⟩, v⟩, (note_cm v).trans (by dsimp only [wbOf]; rw [w]; exact e)⟩
  · obtain ⟨ls, _, w, -⟩ := (wd _ (mem_facts cn.ok lt).1).v; obtain ⟨j, w, e1⟩ := Option.map_eq_some_iff.1 w; obtain rfl : j = _ := by cases j <;> first | exact e1 | cases e1
    obtain ⟨_, _, w, -⟩ := lookup_eq_some_iff.1 w; subst v
    exact ⟨(d.1, _, d.2), ⟨⟨_, by rw [w]; exact mem_append_right _ (.head _), by dsimp only; rw [if_pos (by simp [Body.vpub, wbOf, show k < y.1.As.length from lt])]; exact mem_map_of_mem (mem_filter.2 ⟨m, u⟩)⟩, sp⟩, (note_cm sp).symm.trans e⟩
end LedgerRules.HushGames.OnceLinks
#print axioms LedgerRules.HushGames.OnceLinks.pool_takes
