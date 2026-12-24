import NextBlock.Proofs.NextBlockCalls
import Validator.ValidatorProofs.ClearSide
/-! ByteValidator.quietAny: a block with a mint or none. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open LedgerBytes ExecLedger CallFormat
attribute [local irreducible] H hc block name fmd ByteValidator.dig zidQ digQ nextQ cd tn piece LS.step more Wish.seeds Ord.plan Ord.po Ord.wit Ord.more
theorem quietAny : QuietAny := fun M c nf g r bs v ch e L g0 ms o av pa li by16 sn wl ⟨t, om⟩ => by
  obtain ⟨⟨ro, ⟨q1, -, -, -, ⟨-, q5, -⟩, -⟩, -⟩, he⟩ := Option.ite_none_right_eq_some.1 li
  have q6 := (le_min_iff.1 (by16.trans_eq (congrArg (·.bytes) (Option.some.inj he)).symm)).2
  dsimp only at q6
  obtain ⟨-, _, ks, ys, a1, -, a3, I, j, hh⟩ := j_all ro bs av
  cases pa.symm.trans a1
  have du := due_le I; have := ro.1; have := j.file.1 (c.era ch.len); have := j.brief
  have hl : v.m.hh.length = 32 := by rw [hh, tipOf]; cases bs.getLast?; exacts [rfl, hc_len _ _]
  have rv : ∀ m ∈ o, m.raw.length = 83 ∧ m.raw.take 64 = m.ow ∧ val (m.raw.drop 76) = m.v := fun m u => have := om m u
    ⟨by simp [Mint.raw, this.1], by rw [Mint.raw, List.append_assoc, List.take_left' this.1],
      by rw [Mint.raw, List.drop_left' (by simp [this.1]), ExecLedger.val_le, Nat.mod_eq_of_lt (by omega)]⟩
  have xo : ∀ ex, ex = o.toList.map Mint.raw → (ex.length ≤ 1 ∧ worth ex ≤ (c.br ch.len).sub) ∧ (∀ x ∈ ex, x.length = 83 ∧ val (x.drop 76) < 2 ^ 51) ∧
      (ex.length ≠ 0 → c.Open (c.br ch.len) (ch.len + c.delay + 1)) ∧ ∀ m ∈ o, ex = [m.raw] := by
    rintro _ rfl
    rcases o with _ | m
    · exact ⟨⟨by decide, Nat.zero_le _⟩, nofun, nofun, nofun⟩
    · have := om m rfl; have r := rv m rfl
      exact ⟨⟨le_rfl, by simp [worth, r, this]⟩, List.forall_mem_singleton.2 ⟨r.1, r.2.2 ▸ this.2.1⟩, fun _ => this.2.2.2, by rintro _ ⟨⟩; rfl⟩
  obtain ⟨t1, t2⟩ := lt_min_iff.1 t
  rw [quietQ, stateOf, a3, ← hh, Option.elim_some]
  replace xo := xo _ rfl
  rw [← I.len] at t1 t2 q1 q5 q6 xo wl
  generalize o.toList.map Mint.raw = es at xo ⊢
  have R : LedgerBytes.Raw es := ⟨by omega, xo.2.1⟩
  have O := xo.2.2.1
  have mo := mints_ok R t1
  have w : es.length - 1 = 0 := by omega
  have sp := spend_ok (l := [(v.s.len + 1, LedgerBytes.cb0)]) (fs := []) (d := 0) rfl R ⟨t1, by omega⟩ (by simp [LedgerBytes.cb0]) ⟨t2, mo.2.2.1 ▸ O, nofun⟩ rfl
    ⟨by rw [I.purse.2, ← j.pool.2]; exact j.pool.1, xo.1.2⟩
  have dn : ∀ m ∈ o, ∃ x ∈ mintsOf v.s.len es, (x.t, x.ow, x.v) = (ch.len, m.ow, m.v) := fun m u => ⟨_, List.mem_map_of_mem
    (List.mk_mem_zipIdx_iff_getElem?.2 (by simp [xo.2.2.2 m u] : es[0]? = some m.raw)), by simp only [rv m u, I.len]⟩
  generalize c.word v.s.len = p' at sp wl ⊢
  refine ((next_does (c := c) (s := v.s) (ms := []) (fo := []) t1 I.fr.1 (j.anc.2 _ (List.mem_of_mem_head? j.hd))
    (by simp only [LS.born, List.append_nil, List.flatMap_nil, List.length_map]; exact ⟨by omega, List.forall_mem_map.2 fun _ _ => by simp [Mint.cm]⟩)
    (by rw [List.reverse_cons, List.flatten_concat, I.cur, List.flatMap_nil, List.append_nil]; omega) (I.len ▸ I.files.1)
    (fun i F u => ⟨nr_len (I.files.2 i F u).nr, (j.files i F u).1⟩) g0 ms).sure (n' := 0) (fun _ => id) le_rfl fun x h _ _ _ ⟨l, y⟩ => .here ?_).le (by omega) le_rfl
  have c0 := mo.2.2.2.2
  have sm : ∀ x ∈ quiet es p', x.length < 2 ^ 28 := by simp [quiet]; omega
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := block_ok (y := v.s.len + 1) (by omega) hl (at_len c v.s.len l) rfl sm
  generalize block _ _ _ _ = b at *
  simp only [Nx.at] at b5 b6 b7
  have h2 : rdBlk c v.s.len b.length (quiet es p') = some ((mintsOf v.s.len es, []), _) := (bind_eq (mints_eq _ R.1 (fun x m => (R.2 x m).1) _)).trans (bind_eq (forms_nil _ _ _ rfl))
  have h3 : (moves c b v.s.len).run' (quiet es p') = some ([], [(v.s.len + 1, LedgerBytes.cb0)]) := by
    rw [StateT.run', moves, quiet, bind_eq (cb_eq _ _), b3]; exact congrArg _ (bind_eq (forms_nil _ _ _ rfl))
  refine ⟨⟨_, add_of b1 h2 h3 ch I.len.symm, List.append_nil _, fun m u => (dn m u).imp fun _ => .imp_left (List.mem_append_right _)⟩, fun k u => ?_⟩
  have st := step_of (net := nf.net) (ls := []) b1 h2 rfl mo.1 rfl rfl j.hd ((nx_eq sn.1.1 ..).trans (y k u)) rfl (by simp) (by simp [cover, test]) h3 ⟨rfl, rfl⟩ sp
  obtain ⟨-, -, a3, a4⟩ := nx_iff.1 (y k u)
  simp only [VS.step, bind_ok, orE_ok, pure_ok, test_ok]
  refine ⟨_, ⟨_, st, (), q1, ⟨hc 13 ((c.br v.s.len).bd ++ b.take 196), v.m.pool + (worth es : ℕ), v.m.coins⟩, ?_, (⟨[], [], []⟩, []),
    by simp [proofs, show rlog (quiet es p') = none from rfl, orE, test]; rfl, (), by simp only [List.nil_append]; rw [I.len] at t1; omega, rfl⟩, rfl⟩
  have q : (quiet es p').getD 0 [] = col0 es ∧ (quiet es p').getD 1 [] = [] ∧ (quiet es p').all (·.length < 2 ^ 28) ∧ (leb 0 5).run' [col0 es] = some 0 ∧ (lebE 5 0).length = 1 :=
    ⟨rfl, rfl, by simpa using sm, rfl, rfl⟩
  have bl : b.length ≤ (nf.kit (c.no (c.br v.s.len).bd)).rules.cap c v.s.len := b2.2.trans (by
    simp only [quiet, Rules.cap, List.map, List.sum_cons, List.sum_nil, List.length_nil]; omega)
  have z : es.length = 0 ∨ v.s.len + c.delay < 2 ^ 25 ∧ c.era (v.s.len + c.delay) < 1023 := (em _).imp_right fun x =>
    have := O x; ⟨by have := this.2.1; omega, (era_mono (by omega)).trans_lt this.2.2⟩
  have := j.pool.1; have := xo.1.2
  unfold more
  simp only [need, LS.next, b3, b4, b5, b6, b7, b8, b9, body, q, a3, a4, bl, du.trans_lt q5, mo.2.1, mo.2.2.1, mo.2.2.2.1, w, due_eq sn.1.1, R.1, z,
    xo.1.2, show 0 ≤ v.m.pool + (worth es : ℕ) by omega, Option.map_some, Option.getD_some, List.length_nil, List.append_nil,
    decide_true, true_and, and_self, if_true, bind, Except.bind, pure, Except.pure, List.zip_nil_left, List.forIn_nil, List.flatMap_nil, List.map_nil, List.sum_nil, add_zero, zero_add, Nat.zero_le,
    chunks, List.mapM_nil, List.zipIdx_nil, mul_zero, List.head?_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, if_false]
end ByteValidator
#print axioms ByteValidator.quietAny
