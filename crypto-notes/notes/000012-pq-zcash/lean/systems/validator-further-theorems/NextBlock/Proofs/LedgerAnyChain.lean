import NextBlock.Proofs.NextBlockCalls
import Validator.ValidatorProofs.ClearSide
/-! The ledger after any chain. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open LedgerBytes ExecLedger CallFormat
attribute [local irreducible] H hc block name fmd ByteValidator.dig zidQ digQ nextQ cd tn piece LS.step more Wish.seeds Ord.plan Ord.po Ord.wit Ord.more
namespace LedgerBytes
variable {c : Cfg} {ch : Chain} {w : Wish} {z e} (G : w.Guard c ch z e) (sd : List ℕ)
theorem names_len (O : Ord) (f) : (O.names c ch f).length = O.n := by simp [Ord.names]
include G
theorem plain (a : e.n < 4095 ∧ c.life ≤ 2 ^ 15 ∧ (c.br ch.len).rs ≤ 16 ∧ (c.br ch.len).bd.length = 32 ∧ c.pid.length = 31) :
    let O : Ord := ⟨w, sd⟩; LedgerBytes.Plain c (O.form c ch) (O.R c ch) w.parts := by
  obtain ⟨⟨⟨g0, -⟩, g1, -⟩, -, ⟨-, -, g2, g3⟩, g4, g5⟩ := G
  have := era_mono (c := c) (ch.len.le_add_right c.delay)
  refine ⟨⟨⟨by simp only [Ord.form]; omega, by simp only [Ord.form, Ord.n]; omega, ⟨by simp [Ord.form, Ord.C], by simp [Ord.form], ?_⟩, by simp [Ord.form]⟩,
    by simp only [Ord.form]; omega⟩, ⟨rfl, rfl, rfl, rfl, rfl, g2⟩, ⟨by simp [Ord.form], ?_⟩, by simp only [Ord.form, Ord.R, Ord.C, Ord.n]; omega, rfl, rfl⟩
  · simp only [Ord.form, List.length_append, apply_ite List.length, names_len, List.length_nil]; split <;> omega
  · simp only [Ord.form, List.forall_mem_append]; split <;> simp [Ord.names]
theorem paid_any (k : e.K < 1023) (R t mv) : let f := Ord.form c ⟨w, sd⟩ ch; w.Paid c ch ⟨t, ch.mints ++ [], ch.forms ++ [f], ch.txs ++ [(f, sgf c f R w.parts)], mv⟩ := by
  obtain ⟨-, -, -, g4, g5⟩ := G
  refine ⟨_, _, rfl, List.append_nil _, fun i m => ?_, rfl, List.prefix_iff_getElem?.2 fun i l => ?_⟩
  · obtain ⟨j, u⟩ := List.getElem?_of_mem m
    have l : j < Ord.n ⟨w, sd⟩ := (List.getElem?_eq_some_iff.1 u).1.trans_le g4.2.1
    exact ⟨j, l, c.ix w.l, by omega, .inl ((List.getElem?_append_left (by rwa [names_len])).trans (by simp [Ord.names, l, Ord.inp, u, InW.yc, Note.nf]))⟩
  · rw [List.length_map, List.length_zipIdx] at l
    have : i < Ord.n ⟨w, sd⟩ := l.trans_le g4.2.2.1
    simp only [Ord.form, List.getElem?_map, List.getElem?_range this, Option.map_some, List.getElem_map, List.getElem_zipIdx, zero_add, Ord.out, List.getD_eq_getElem _ _ l, Form.alc, Form.Ac]
end LedgerBytes
set_option maxHeartbeats 1600000 in
theorem ledAny : LedAny := fun M c nf hm g r bs v ch w z e L g0 ms av pa li G np => by
  intro b
  have hb : c.no (c.br ch.len).bd = b := rfl
  clear_value b
  simp only [limL, hb] at li
  obtain ⟨⟨ro, ⟨q1, q2, q3, q5, q6, q7⟩, ⟨s1, s2⟩, s3⟩, he⟩ := Option.ite_none_right_eq_some.1 li
  obtain ⟨o, _, ks, ys, a1, -, a3, I, j, hh⟩ := j_all ro bs av
  cases pa.symm.trans a1
  have R7 := ro.2 _ (kit_mem b)
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast s1, Option.getD_some] at s3 he
  have lm := List.getLast_mem s1
  generalize List.getLast _ s1 = zl at s3 he lm
  replace he := Option.some.inj he
  have e1 := congrArg (·.price) he; have e2 := congrArg (·.K) he; have e3 := congrArg (·.n) he; have e4 := congrArg (·.bytes) he
  dsimp only at e1 e2 e3 e4
  replace e4 := le_min_iff.1 e4.ge
  obtain ⟨e3, e5⟩ := le_min_iff.1 e3.ge
  replace e5 : (w.parts.length + 1) / 2 ≤ _ := Nat.le_of_mul_le_mul_left ((G.2.2.2.1.1.ge.trans G.2.2.2.1.2.2.2.2.1).trans e5) Nat.two_pos
  have e6 : e.n < 4095 := by have := congrArg (·.n) he; dsimp only at this; omega
  simp only [le_min_iff] at e5
  clear he li
  have := ro.1; have := o.lag; have V := I.valid; have il := I.len
  have S : Fit c ch := ⟨j.born, j.len, fun f => (j.file.1 f).trans (by omega)⟩
  obtain ⟨⟨-, g1, -⟩, ⟨-, g2⟩, ⟨-, -, -, g3⟩, g4, g5⟩ := id G
  have l0 : 0 < w.l := by
    obtain ⟨i, m⟩ := List.exists_mem_of_ne_nil w.ins fun x => by rw [x] at g3; simp at g3; omega
    obtain ⟨u, a, y⟩ := (g2 i m).2.2.2.1
    omega
  have sl : (nf.net.steps.getD b []).findIdx (c.ix w.l ≤ ·.1) < _ := List.findIdx_lt_length_of_exists ⟨zl, lm, decide_eq_true (by omega)⟩
  have s4 := s3 _ (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem sl))
  have s5 := of_decide_eq_true (List.findIdx_getElem (w := sl))
  rw [← List.getD_eq_getElem _ (0, []) sl] at s4 s5
  have := era_mono (c := c) (ch.len.le_add_right c.delay); have ie := ix_le (c := c) g5.1; have br := j.brief
  refine ⟨⟨q1, by omega⟩, ?_⟩
  have nf' := names_free G S (by omega) np
  rw [deal, stateOf, pa, a3, ← hh, Option.getD_some, Option.elim_some]
  rw [Wish.ord] at nf' ⊢
  generalize w.seeds c ch _ = sd at nf'
  have P := plain G sd ⟨by omega, by omega, q3, q2, o.pid⟩
  have pd := paid_any G sd (by omega)
  have rl := rel_any G S (by omega) nf.net hm sd
  have Rl : w.a.t ≤ Ord.R c ⟨w, sd⟩ ch := le_max_left _ _
  have Re : Ord.R c ⟨w, sd⟩ ch = max w.a.t (min ((w.parts.length + 1) / 2) (c.br ch.len).rs) := rfl
  obtain ⟨nm, hn⟩ := slots_ok o P.ok.1 rfl (names_len _) nf' j.names
  have al := j.anc.1; have sz := I.files.1
  have a1 : v.s.anc[ch.len - w.l]? = some v.s.anc[ch.len - w.l]! := by simp [show ch.len - w.l < v.s.anc.length by omega]
  have a2 : v.s.files[c.ix w.l]? = some v.s.files[c.ix w.l]! := by simp [show c.ix w.l < v.s.files.size by omega]
  have a0 := j.hd
  have fL : ∀ (i : ℕ) F, v.s.files[i]? = some F → FL F := fun i F u => ⟨nr_len (I.files.2 i F u).nr, (j.files i F u).1⟩
  have rt := I.anc _ _ a1 (by omega)
  rw [show ch.len - (ch.len - w.l) = w.l by omega] at rt
  have rn : (tn 23 (ch.leaf c w.l) 40 0).length = 64 := by rw [tn, H_len]
  have du := due_le I
  unfold dealAt
  dsimp only at P pd rl ⊢
  have fe : (Ord.form c ⟨w, sd⟩ ch).t = ch.len ∧ (Ord.form c ⟨w, sd⟩ ch).l = w.l ∧ (Ord.form c ⟨w, sd⟩ ch).n = w.parts.length ∧ (Ord.form c ⟨w, sd⟩ ch).fee = w.fee := ⟨rfl, rfl, rfl, rfl⟩
  have Ce : Ord.C ⟨w, sd⟩ = (w.parts.length + 1) / 2 := rfl
  have Fo := I.files.2 _ _ a2; have Fp := j.files _ _ a2
  generalize v.s.files[c.ix w.l]! = F, v.s.anc[ch.len - w.l]! = an at a1 a2 rt Fo Fp
  obtain ⟨_, lw⟩ := an
  cases rt
  generalize Ord.form c _ ch = f at P pd rl hn fe
  obtain ⟨f1, f2, f3, f4⟩ := fe
  have pl := P.ok.1.len; have pr := P.R.1
  have nd := next_does (c := c) (s := v.s) (ms := []) (fo := [f]) (by rw [il]; omega) I.fr.1 (j.anc.2 _ (List.mem_of_mem_head? a0))
    (by simp only [LS.born, List.append_nil, List.flatMap_singleton, List.length_append, List.length_map, List.forall_mem_append]; exact ⟨by omega, List.forall_mem_map.2 fun _ _ => by simp [Mint.cm], P.len.1⟩)
    (by rw [List.reverse_cons, List.flatten_concat, I.cur, List.length_append, List.flatMap_singleton]
        exact (grow_le o j.file.2 ((List.length_take_le _ _).trans (by omega))).2.trans (by omega)) (il ▸ sz) fL
  refine ((zid2 _ (j.anc.2 _ (List.mem_of_getElem? a1)) Fp.1 g0 ms).sure (fun _ => id) le_rfl fun zd h1 ms _ _ ⟨l1, y1⟩ => (dg (n := 9999) (.inl rfl) _ (by decide) (core_any P ⟨rn, l1⟩).2 h1 ms).sure
    (fun _ => id) le_rfl fun y h2 ms k2 _ ⟨l2, y2⟩ => (nd h2 ms).sure (n' := 0) (fun _ => id) le_rfl fun x h3 ms k3 _ ⟨l3, y3⟩ => .here ?_).le (by omega) le_rfl
  rw [← f3] at Ce Re g4 e5
  rw [← Re] at g4
  clear Re
  have xe : ∀ i, let x := (f.kern c (Ord.R c ⟨w, sd⟩ ch) w.parts (tn 23 (ch.leaf c w.l) 40 0) zd).st c nf.net F y i
      x.br = b ∧ x.step < (nf.net.steps.getD b []).length ∧ x.K = ((nf.kit b).at x.step).tb.K ∧ x.e ≤ x.K ∧ x.K < 1023 ∧ x.ty.length = 32 := fun i => by
    simp only [Core.st, Core.grp, Form.kern, f1, f2, hb]; exact ⟨trivial, sl, s4.1, s5, s4.2.1.trans_lt s4.2.2.1, s4.2.2.2⟩
  have ft := fun i l (st as : Str) (u : st.length = 420) => st_fits P (g := i) as (by simp [rn, l1, l2, (fL _ _ a2).1, u] : [_, zd, y.1, F.nr.1, st].map List.length = _) g4.1 l
    ⟨f2 ▸ Fo.len, Fo.whole⟩ (xe i).2.2.2
  have fn := Fo.len
  refine ⟨⟨rfl, rfl, Rl, by dsimp only; omega, by dsimp only; omega⟩, fun i l => ?_, _, pd (Ord.R c ⟨w, sd⟩ ch) (f.t + 1) (ch.moves ++ moved c f (Ord.R c ⟨w, sd⟩ ch) w.parts (f.t + 1)), fun k l st as sl u1 u2 => ?_⟩
  · have := rl zd y (F := F) (fun f b => ⟨Fo.tops f b, Fp.2.2.2 f b⟩) i l
    refine ⟨this.1, this.2.1, ⟨rfl, this.2.2⟩, ⟨ft i (Ce ▸ l) _ _ (zero_len _), rfl, Ce.symm, rfl, rfl, (xe i).1, (xe i).2.1.trans_le s2, (xe i).2.1, (xe i).2.2.1, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have := List.sum_le_card_nsmul (F.recs.map List.length) 22024 (List.forall_mem_map.2 fun r m => by have := Fp.2.2.1 r m; have := Fo.whole r m; omega)
    refine (List.length_flatten.trans_le this).trans_lt ?_
    rw [List.length_map, smul_eq_mul]; omega
  dsimp only at u1 ⊢
  rw [Ce] at u1 ⊢
  rw [← f1, ← f2] at a1; rw [← f2] at a2 y1
  obtain ⟨b0, b1⟩ := block_any (net := nf.net) (hh := v.m.hh) (x := x) (y := y) (sl := sl) P (il.trans f1.symm) a0 a1 a2 hn ⟨f2 ▸ rn, l1⟩ u1 (by omega)
  rw [f2] at b1
  generalize List.flatten _ ++ List.flatten _ = sb at b0 b1
  have hl : v.m.hh.length = 32 := by rw [hh, tipOf]; cases bs.getLast?; exacts [rfl, hc_len _ _]
  have p1 := (piece_eq P).2; have := LedgerBytes.flat_len P.ok.1.as; have := LedgerBytes.flat_len P.len.1; have := LedgerBytes.flat_len P.len.2; have := flat_parts w.parts
  have := leb_len 5 1 ((f.n + 1) / 2) (by omega); have := leb_len 5 3 sl.length (by omega)
  have nl : f.nf.length ≤ 2 * f.n := by split at pl <;> omega
  have c0 : (col0 []).length = 2 := by decide
  have cl : (∀ y ∈ f.cols w.parts (col0 []) sb sl, y.length < 2 ^ 28) ∧ 244 + ((f.cols w.parts (col0 []) sb sl).map List.length).sum ≤ (nf.kit b).rules.r[9]! := by
    simp only [Form.cols, List.forall_mem_cons, List.map, List.sum_cons, List.length_append, List.length_cons, List.length_nil, List.sum_nil, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    omega
  obtain ⟨d1, d2, d3, -⟩ := block_ok (y := f.t + 1) (by omega) hl l3 rfl cl.1
  obtain ⟨p2, p3, p4⟩ := b1 ⟨d1, d2.1, d3⟩ (List.forall_mem_map.2 fun i m => ft i (List.mem_range.1 m) _ _ (u1 i (List.mem_range.1 m)).1)
  have wa := w_any P
  have sp := split_sum c.delay ch.len ch.mints
  have tp := List.sum_le_card_nsmul (F.recs.map ntops) 342 (List.forall_mem_map.2 Fp.2.2.1)
  rw [List.length_map, smul_eq_mul] at tp
  obtain ⟨m', p5⟩ := more_pass (ru := (nf.kit b).rules) (K := zl.1) (br := b) (nm := nm) (p := v.s.purse) (st := sb) (sl := sl) (ll := (f.kern c (Ord.R c ⟨w, sd⟩ ch) w.parts (tn 23 (ch.leaf c w.l) 40 0) zd).ll)
    (xs := (List.range ((f.n + 1) / 2)).map fun i => ((f.kern c (Ord.R c ⟨w, sd⟩ ch) w.parts (tn 23 (ch.leaf c w.l) 40 0) zd).st c nf.net F y i).fill (st i) (as i))
    (y3 k l) l3 hl ⟨rfl, cl.1, rfl, rfl, cl.2⟩ ⟨P.zero.1, P.zero.2.1, P.zero.2.2.1, P.zero.2.2.2.1 ▸ List.forall_mem_map.2 P.zero.2.2.2.2.2, wa.1.1, wa.2.2.2.2, by
      have := j.pool; unfold Chain.pool at g3; omega⟩ (by rw [il, ← f1]; exact ⟨pr.2.2.1, pr.2.2.2, wa.2.2.2.1⟩) (by rw [il]; exact ⟨by omega, g5.2.2.1, g5.2.2.2.1, fun e F u => (j.files e F u).2.1⟩)
    ⟨by simp, by simp; omega, List.forall_mem_map.2 fun i _ => ⟨(xe i).2.1, tp.trans (by omega)⟩⟩
    ⟨(Nat.mul_le_mul e1.le (by rw [P.zero.2.2.2.1, ← List.length_flatten]; omega)).trans (g4.2.2.2.2.2.2.trans f4.ge), by dsimp only; omega, by dsimp only; omega,
      Nat.add_le_of_le_sub q7 ((Nat.mul_le_mul_right _ e5.2).trans (Nat.div_mul_le_self _ _))⟩
  rw [il] at p5
  have p4 := p4 k (y3 k l) (f2 ▸ y1 k (k2.1.trans (k3.1.trans l))) (y2 k (k3.1.trans l))
  rw [f1, hb] at p4
  exact ⟨f1 ▸ p2 ch f1.symm, _, m', _, p4, rfl, p5, rfl, p3⟩
theorem quietAny : QuietAny := fun M c nf g r bs v ch e L g0 ms av pa li t => by
  obtain ⟨⟨ro, ⟨q1, -, -, -, ⟨-, q5, q6⟩, -⟩, -⟩, -⟩ := Option.ite_none_right_eq_some.1 li
  obtain ⟨o, _, ks, ys, a1, -, a3, I, j, hh⟩ := j_all ro bs av
  cases pa.symm.trans a1
  have du := due_le I; have := ro.1; have := j.file.1 (c.era ch.len); have := j.brief
  have hl : v.m.hh.length = 32 := by rw [hh, tipOf]; cases bs.getLast?; exacts [rfl, hc_len _ _]
  rw [quietQ, stateOf, a3, ← hh, Option.elim_some]
  rw [← I.len] at t q1 q5 q6
  refine ((next_does (c := c) (s := v.s) (ms := []) (fo := []) t I.fr.1 (j.anc.2 _ (List.mem_of_mem_head? j.hd))
    (by simp only [LS.born, List.append_nil, List.flatMap_nil, List.length_map]; exact ⟨by omega, List.forall_mem_map.2 fun _ _ => by simp [Mint.cm]⟩)
    (by rw [List.reverse_cons, List.flatten_concat, I.cur, List.flatMap_nil, List.append_nil]; omega) (I.len ▸ I.files.1)
    (fun i F u => ⟨nr_len (I.files.2 i F u).nr, (j.files i F u).1⟩) g0 ms).sure (n' := 0) (fun _ => id) le_rfl fun x h _ _ _ ⟨l, y⟩ => .here ?_).le (by omega) le_rfl
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := block_ok (y := v.s.len + 1) (cs := quiet []) (by omega) hl l rfl (by decide)
  generalize block _ _ _ _ = b at *
  have h2 : rdBlk c v.s.len b.length (quiet []) = some (([], []), _) := (bind_eq (mints_eq _ (es := []) (by decide) nofun _)).trans (bind_eq (forms_nil _ _ _ rfl))
  have h3 : (moves c b v.s.len).run' (quiet []) = some ([], [(v.s.len + 1, LedgerBytes.cb0)]) := by
    rw [StateT.run', moves, quiet, bind_eq (cb_eq _ _), b3]; exact congrArg _ (bind_eq (forms_nil _ _ _ rfl))
  refine ⟨⟨_, add_of b1 h2 h3 ch I.len.symm⟩, fun k u => ?_⟩
  have st := step_of (net := nf.net) (ls := []) (p := v.s.purse) b1 h2 rfl (by simp) rfl rfl j.hd (y k u) rfl (by simp) (by simp [cover, test]) h3 ⟨rfl, rfl⟩
    (by simp [spend, move1, made, LedgerBytes.cb0, Move.coins, Move.Ok, Option.bind_eq_some_iff]; omega)
  obtain ⟨-, -, a3, a4⟩ := nx_iff.1 (y k u)
  simp only [VS.step, bind_ok, orE_ok, pure_ok, test_ok]
  refine ⟨_, ⟨_, st, (), q1, ⟨hc 13 ((c.br v.s.len).bd ++ b.take 196), v.m.pool, v.m.coins⟩, ?_, (⟨[], [], []⟩, []), by simp [proofs, show rlog (quiet []) = none from rfl, orE, test]; rfl, (),
    by simp only [List.nil_append]; rw [I.len] at t; omega, rfl⟩, rfl⟩
  have q : (quiet []).getD 0 [] = col0 [] ∧ (quiet []).getD 1 [] = [] ∧ (quiet []).all (·.length < 2 ^ 28) ∧ (leb 0 5).run' [col0 []] = some 0 ∧ (lebE 5 0).length = 1 ∧ (col0 []).length = 2 :=
    ⟨rfl, rfl, by decide, rfl, rfl, rfl⟩
  have bl := b2.2.trans q6
  unfold more
  simp only [need, LS.next, b3, b4, b5, b6, b7, b8, b9, body, q, a3, a4, bl, du.trans_lt q5, j.pool.1, Option.getD_some, List.length_nil, List.append_nil, Nat.cast_zero, Nat.zero_sub,
    decide_true, and_self, if_true, bind, Except.bind, pure, Except.pure, List.zip_nil_left, List.forIn_nil, List.flatMap_nil, List.map_nil, List.sum_nil, add_zero, Nat.zero_le, true_or,
    chunks, List.mapM_nil, List.zipIdx_nil, mul_zero, List.head?_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, if_false]
end ByteValidator
#print axioms ByteValidator.quietAny
#print axioms ByteValidator.ledAny
