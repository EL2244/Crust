import Acceptance.AcceptanceProofs.PaymentBlock
/-! V's ledger takes the payment. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LedgerBytes
open ExecLedger CallFormat
attribute [local irreducible] H hc block tq grow shut zid name fmd climb ByteValidator.dig
variable {c : Cfg} {W : Wal} {X : Type} {fl : Nets X} {L : ℕ} (ok : W.Ok c fl L)
theorem one_list (a : ℕ) : (((∅ : Std.HashMap ℕ ℕ).insert a 1).toList.filter (2 < ·.2)).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  rintro ⟨k, v⟩ m
  rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, Std.HashMap.getElem?_insert] at m
  split at m <;> simp_all
  omega
theorem cd_le {a a' b} (h : a ≤ a') : cd a b ≤ cd a' b := Nat.div_le_div_right (by omega)
def paid (W : Wal) (c : Cfg) (net : Net) : List (Form × Signed) × List (ℕ × Move) :=
  ([(W.form c, sgn W c)], [(W.t + 1, ⟨[(sgn W c).txc, (sgn W c).tpc], [], []⟩), (W.t + 1, cb0)])
include ok
theorem names_ok {S0} (z : ∀ z, z ∉ S0) : ∃ S, ([W.form c].flatMap (·.slots c)).foldlM (file1 c) S0 = some S := by
  have n := ok.names
  simp only [Wal.names, List.nodup_cons, List.mem_singleton] at n
  rcases era_window ok.net.1 ok.time.2.1 ok.time.2.2.1 with e | ⟨p, e⟩ <;> rw [e] at n <;>
    simp [Form.slots, List.range_succ, file1, Slot.filed, Wal.form, Wal.names, Std.HashSet.contains_insert, *]
theorem form_ok : (W.form c).Ok c ∧ W.t < 2 ^ 25 := by
  have := ok.val; have t := ok.time; have := era_mono (c := c) (W.t.le_add_right c.delay); unfold Wal.Time at t
  exact ⟨⟨by simp only [Wal.form]; omega, by simp only [Wal.form]; omega, ⟨by simp [Wal.form], rfl, nf_len.1⟩, by simp [Wal.form]⟩, by omega⟩
set_option maxHeartbeats 800000 in
theorem pay_step {s : LS} {m an x lw zd y} {F : FS} {st as sl : Str} (S : St s m W.v) (e : s.len = W.t ∧ s.ms = []) (N : ∀ (i : ℕ) F, s.files[i]? = some F → F.N = 0)
    (h8 : s.anc.head? = some an) (k : [x.r.2.1, x.r.2.2, x.F.nr.1, x.zd].map List.length = [64, 40, 32, 32]) (a1 : s.anc[W.t - W.l]? = some ((W.core c zd).rt, lw))
    (a2 : s.files[c.ix W.l]? = some F) (a3 : F.recs = recs0 (c.ix W.l)) (l : [zd, y.1, F.nr.1].map List.length = [32, 32, 32]) (u : st.length = 420 ∧ as.length = 180 ∧ sl.length ≤ L) :
    let cs := W.cols c (col0 []) (st ++ as) sl; let b := block (W.t + 1) m.hh x cs
    ∃ s' m' q, q.ys = [⟨W.form c, [], [(W.stmt c fl.net zd y F.nr).fill st as]⟩] ∧ (rlog q.cols).map (·.1) = some [([0], sl)] ∧
      (∀ ch : Chain, ch.len = W.t → ch.add c b = some ⟨W.t + 1, ch.mints ++ [], ch.forms ++ [W.form c], ch.txs ++ (paid W c fl.net).1, ch.moves ++ (paid W c fl.net).2⟩) ∧
      ∀ g, nx c g s an [] [W.form c] = some x → zid g W.l lw F.fw = some zd → ByteValidator.dig g 1 rNx (W.core c zd).enc = some y →
        (s.step c fl.net g b = some (s', q) ∧ q.br = 0) ∧ more c fl.net fl.k0.rules g s s' m b q = .ok m' := by
  intro cs b
  have w := w_eq ok; have v := ok.val; have t := ok.time; have r := ok.caps; have pl := ok.len.2; unfold Wal.Time Wal.Caps at *
  dsimp only at r w
  have l0 := leb_len 5 2 W.p0.length (by omega); have l1 := leb_len 5 2 W.p1.length (by omega); have l2 := leb_len 5 3 sl.length (by omega)
  have nl : (W.form c).nf.length ≤ 4 ∧ (W.form c).nf.flatten.length ≤ 128 := by cases e : c.pb W.l <;> simp [Wal.form, Wal.names, Note.nf, e]
  have cl : (W.form c).as.flatten.length = 32 ∧ (W.form c).cms.flatten.length = 124 ∧ (col0 []).length = 2 := by simp [Wal.form, col0, lebE]
  have q0 : ∀ z ∈ cs, z.length < 2 ^ 28 := by simp only [cs, Wal.cols, List.forall_mem_cons, List.length_append, ExecLedger.le_len, cl, ptl, phd, List.length_drop, List.length_take, List.length_cons, List.length_nil, List.sum_nil, List.not_mem_nil, false_imp_iff, implies_true, and_true]; omega
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := block_ok (cs := cs) r.1 S.pool.2 k rfl q0
  obtain ⟨e1, -, e4, e5⟩ := S.e
  obtain ⟨nm, hn⟩ := names_ok ok e1
  have br := br0 ok le_rfl
  have br' : c.br (W.form c).t = c.b0 := br
  have w3 : ¬ (W.form c).w / 2 ^ 66 % 4 = 3 := fun h => by rw [Wal.form, w.2.1] at h; cases h
  have n2 : ((W.form c).n + 1) / 2 = 1 := (by decide : (2 + 1) / 2 = 1)
  have R1 := w.2.2.2.2.2.2.2.1
  let x0 := (W.stmt c fl.net zd y F.nr).fill st as
  let E : Ext := ⟨1, [], [], [], st ++ as, (W.core c zd).ll⟩
  have sk := stmt_ok ok l u.1 as
  have h2 : rdBlk c W.t b.length cs = some (([], [W.form c]), _) := (bind_eq (mints_eq _ (es := []) (by decide) nofun _)).trans (bind_eq (forms_eq ok [] _ _ b2.1))
  have h13 : (moves c b W.t).run' cs = some (paid W c fl.net) := by
    rw [StateT.run', moves, b3, show cs = col0 [] :: cs.tail from rfl, bind_eq (cb_eq _ _), show _ :: cs.tail = W.cols c _ (st ++ as) sl from rfl]
    rw [bind_eq (forms_eq ok _ _ _ b2.1)]
    simp only [List.mapM_cons, List.mapM_nil, Form.clear, show (W.form c).tl = 0 from rfl, Nat.zero_min, num0, many, if_neg w3, n2, br', R1, bind_assoc, pure_bind]
    exact congrArg _ (bind_eq (parts_eq (fun _ p => p) ..))
  refine ⟨s.next c [] [W.form c] nm x (∅, 0), ⟨hc 13 (c.b0.bd ++ b.take 196), m.pool - W.fee, ∅⟩, ⟨0, [], [⟨W.form c, [], [x0]⟩], [E], cs, [([x0], sl)]⟩,
    rfl, congrArg _ (rlog_eq (by omega) ..), add_of b1 h2 h13, fun g h hz hy => ⟨⟨?_, rfl⟩, ?_⟩⟩
  · have h3 : ([W.form c].mapM (ext c) : Rd _) [[], [], [], [], [], ptl W.p0 ++ ptl W.p1, phd W.p0 ++ phd W.p1, [], st ++ as, [1, 0, 0, 0, 0, 1, 1], lebE 5 sl.length ++ sl, []] =
        some ([E], [[], [], [], [], [], [], [], [], [], [1, 0, 0, 0, 0, 1, 1], lebE 5 sl.length ++ sl, []]) := by
      simp only [List.mapM_cons, List.mapM_nil, ext, if_neg w3, n2, br', R1, if_pos (show (W.form c).tl = 0 from rfl), bind_assoc, pure_bind]
      refine (bind_eq (parts_eq (fun x p => le 4 x ++ fmd x p) ..)).trans ?_
      exact Get (st ++ as) _ (nil _) (by rw [List.length_append, u.1, u.2.1]) rfl
    have h6 : mine c fl.net g s (W.form c) E = some ⟨W.form c, [], [x0]⟩ := by
      have f := form_ok ok
      have ke : (⟨2, 1, W.l, 0, W.fee, 0, c.b0.bd, [], (W.core c zd).rt, zd, (W.form c).as, (W.form c).cms, (W.core c zd).ll, (W.form c).nf⟩ : Core) = W.core c zd := rfl
      have fe : (W.form c).t = W.t ∧ (W.form c).l = W.l ∧ (W.form c).n = 2 ∧ (W.form c).ex = 0 ∧ (W.form c).fee = W.fee ∧ (W.form c).vbal = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have f0 : x0.Fit0 := ⟨⟨by have := sk.1.1; simp only [x0] at *; simp only [this, Nat.zero_le, List.length_nil, and_self], sk.1.2.1, nofun⟩, sk.1.1.2.1⟩
      simp only [mine, bind, fe, f, br, e.1, a1, a2, a3, hz, E, ke, hy, test, and_self, if_true, Option.bind_some, (core_eq ok (List.cons.inj l).1).1, Nat.reduceAdd, Nat.reduceDiv, chunks,
        List.range_one, List.map_cons, List.map_nil, Nat.zero_div, List.getD_cons_zero, mul_one, List.take_left' u.1, List.drop_left' u.1, List.take_of_length_le u.2.1.le,
        show idsOf [] = [] from rfl, List.forall_mem_singleton]
      rw [if_pos (by exact f0), if_pos (by simp)]; rfl
    have h7 : mines c fl.net g s [W.form c] [E] = some [⟨W.form c, [], [x0]⟩] := by rw [mines, h6, Option.bind_some, mines]; rfl
    have sf : (sgn W c).Fits := by simp [Signed.Fits, sgn, Wal.form, ok.net.1.pid, ok.net.2.1]; omega
    have := step_of (p := (∅, 0)) (ls := [([x0], sl)]) b1 ((congrArg (rdBlk c · _ _) e.1).trans h2) h3 (by simp) hn h7 h8 h
      ((if_neg Bool.false_ne_true).trans (rlog_eq (by omega) ..)) (by simp) (by simp [cover, once, test, Std.HashSet.size_insert]) ((congrArg (fun t => (moves c b t).run' cs) e.1).trans h13) ⟨rfl, by
        simp only [paid, signsB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨sf, rfl, fun x => x.1.false⟩, trivial⟩, sk.2.2.2, rfl, rfl⟩⟩
      (by simp [spend, paid, move1, made, cb0, Move.coins, Move.Ok, e4, e.1, Option.bind_eq_some_iff, Wal.form]; omega)
    rwa [e.1, br, no0] at this
  · obtain ⟨-, -, a3, a4⟩ := nx_iff.1 h
    obtain ⟨ty, _, -, se, -⟩ := steps ok
    have n0 : (leb 0 5).run' [col0 []] = some 0 := rfl
    have pc : piece (W.form c) = cs.getD 1 [] := by rw [piece, if_neg w3]; simp [cs, Wal.cols, show (W.form c).pl = [_, _] from rfl, show (W.form c).vbal = 0 from rfl, show (W.form c).ex = 0 from rfl, show (W.form c).tl = 0 from rfl]
    have q : cs.getD 0 [] = col0 [] ∧ cs.all (·.length < 2 ^ 28) := ⟨rfl, by simpa using q0⟩
    have bl : b.length ≤ fl.k0.rules.r[9]! := b2.2.trans (by
      simp only [cs, Wal.cols, List.map, List.sum_cons, List.length_append, ExecLedger.le_len, cl, ptl, phd, List.length_drop, List.length_take, List.length_cons, List.length_nil, List.sum_nil, List.not_mem_nil, false_imp_iff, implies_true, and_true]; omega)
    have fe : (W.form c).w = W.l % 2 ^ 15 + 2 ^ 15 * W.fee ∧ (W.form c).l = W.l ∧ (W.form c).n = 2 ∧ (W.form c).ex = 0 ∧ (W.form c).fee = W.fee ∧ (W.form c).vbal = 0 ∧
      (W.form c).tl = 0 ∧ (W.form c).pl = [W.p0.length, W.p1.length] ∧ x0.step = 0 ∧ x0.g = 0 ∧ x0.R = 1 ∧ x0.recs = recs0 (c.ix W.l) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sk.2.2.1, rfl, rfl, rfl⟩
    have fr : fl.k0.rules.r[5]! * ((cs.getD 1 []).length + 32 + 124 + 32 * (W.form c).nf.length + (st ++ as).length + (W.p0.length + W.p1.length)) ≤ W.fee :=
      (Nat.mul_le_mul_left _ (by simp [cs, Wal.cols]; omega)).trans r.2.2.2.1
    have T := (recs_ok ok (c.ix W.l)).2
    have c1 := cd_le (b := fl.k0.rules.r[25]!) T; have c2 := cd_le (b := fl.k0.rules.r[29]!) T
    have z0 : s.files[c.era W.t]?.elim 0 (·.N) = 0 := by cases i : s.files[c.era W.t]?; exacts [rfl, N _ _ i]
    have z1 : ∀ b, cd 0 b = 0 := fun b => by rcases b with _ | b <;> simp [cd]
    have p0 := S.pool.1
    rw [e.1] at a3 a4
    have n1 : (W.l % 2 ^ 15 + 2 ^ 15 * W.fee < 2 ^ 71 ∧ 2 < fl.k0.rules.r[7]! ∧ 1 ≤ fl.k0.rules.r[10]! ∧ 1 ≤ fl.k0.rules.r[11]! ∧ 1 ≤ fl.k0.rules.r[12]! ∧ 1 ≤ fl.k0.rules.r[15]! ∧ W.fee ≤ W.v) := by omega
    simp only [more, need, LS.next, List.head?_cons, e.1, e.2, br, b, b3, b4, b5, b6, b7, b8, b9, body, q, n0, show List.length (block _ _ _ _) ≤ _ from bl, Option.getD_some, List.zip_cons_cons, List.zip_nil_left, List.forIn_cons,
      List.forIn_nil, List.headD_cons, pc, fe, w, n1, t, pl, List.all_cons, a3, a4, List.append_nil, List.filter_nil, List.foldl]
    simp [cl, a4, e5, E, se, z0, z1, p0, n1, fe, pc, one_list, chunks, bind, Except.bind, pure, Except.pure, fr, fr.trans (Nat.le_add_left _ c.b0.sub),
      show (lebE 5 0).length = 1 from rfl, -List.getD_eq_getElem?_getD, -List.length_append]
    rw [if_pos (by omega)]
end ByteValidator.LedgerBytes
