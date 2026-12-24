import Acceptance.AcceptanceProofs.LedgerCalls
/-! Blocks with no form. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LedgerBytes
open ExecLedger CallFormat
attribute [local irreducible] H hc block tq grow shut zid
variable {c : Cfg} {net : Net} {g : Log} {s : LS} {b : Str}
theorem nx_iff {an ms} {fo : List Form} {x} : nx c g s an ms fo = some x ↔ grow c g (s.born c ms fo) s.len s.fr an = some x.r ∧ shut c g (fo.flatMap (·.filed c) :: s.cur) s.len s.files = some x.fs ∧
    x.fs[min (c.ix (s.len + 1)) 1023]? = some x.F ∧ zid g (s.len + 1) x.r.2.2 x.F.fw = some x.zd := by
  simp only [nx, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  exact ⟨by rintro ⟨_, a, _, b, _, c, _, d, rfl⟩; exact ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨_, a, _, b, _, c, _, d, rfl⟩⟩
theorem step_of {cs ms fs r0 xs r1 nm ys an x w ls l p} (h1 : cols b = some cs) (h2 : rdBlk c s.len b.length cs = some ((ms, fs), r0))
    (h3 : (fs.mapM (ext c) : Rd _) r0 = some (xs, r1))
    (h4 : (∀ m ∈ ms, m.t = s.len ∧ m.t < 2 ^ 25 ∧ m.i < 1024 ∧ m.v < 2 ^ 51 ∧ m.ow.length = 64) ∧ ms.map (·.i) = List.range ms.length)
    (h5 : (fs.flatMap (·.slots c)).foldlM (file1 c) s.names = some nm) (h6 : mines c net g s fs xs = some ys)
    (h8 : s.anc.head? = some an) (h9 : nx c g s an ms fs = some x)
    (h10 : (if ys.isEmpty then some ([], r1) else rlog r1) = some w) (h11 : ∀ x ∈ w.2, x = []) (h12 : cover (ys.flatMap (·.st)).toArray w.1 = some ls)
    (h13 : (moves c b s.len).run' cs = some l) (h7 : ys.flatMap (·.ids) = l.2.flatMap (·.2.ids) ∧ signsB ys l.1)
    (h14 : spend c s l.2 ms fs = some p) : s.step c net g b = some (s.next c ms fs nm x p, ⟨c.no (c.br s.len).bd, ms, ys, xs, cs, ls⟩) := by
  obtain ⟨a1, a2, -⟩ := nx_iff.1 h9
  rw [LS.born] at a1
  simp only [LS.step, LS.next, bind, h1, h2, h3, test, if_pos h4, h5, h6, if_pos h7, h8, a1, a2, h10, if_pos h11, h12, h13, h14, Option.bind_some, pure]
theorem add_of {cs ms fs r0 l t} (h1 : cols b = some cs) (h2 : rdBlk c t b.length cs = some ((ms, fs), r0)) (h3 : (moves c b t).run' cs = some l) (ch : Chain) (e : ch.len = t) :
    ch.add c b = some ⟨t + 1, ch.mints ++ ms, ch.forms ++ fs, ch.txs ++ l.1, ch.moves ++ l.2⟩ := by
  subst e
  show (cols b).bind (fun cs => ((rdBlk c ch.len b.length).run' cs).bind _) = _
  rw [h1, Option.bind_some, StateT.run', h2]
  exact congrArg (Option.bind · _) h3
theorem no0 : c.no c.b0.bd = 0 := by simp [Cfg.no, List.findIdx_cons]
def cb0 : Move := ⟨[frame 31 (2 * 2 ^ 48 + 3 * 2 ^ 40 + 52 * 0) []], [], []⟩
theorem many_get {k w} (r : Str) : ∀ (l : List Str) {s : List Str}, k < s.length → s.getD k [] = l.flatten ++ r → (∀ x ∈ l, x.length = w) →
    many (get k w) l.length s = some (l, s.set k r)
  | [], s, h, e, _ => by rw [← show _ = r from e]; simp [many, pure, StateT.pure, h]
  | x :: l, s, h, e, u => by
    rw [List.length_cons, many, bind_eq (get_app x _ (e.trans (List.append_assoc _ _ _)) (u x (.head _))),
      bind_eq (many_get r l (by simpa) (by simp [h]) fun y m => u y (.tail _ m)), List.set_set]; rfl
def mintsOf (t : ℕ) (es : List Str) : List Mint := es.zipIdx.map fun z => ⟨t, z.2, z.1.take 64, val (z.1.drop 76)⟩
theorem mints_eq (t) {es : List Str} (l : es.length ≤ 1) (u : ∀ x ∈ es, x.length = 83) (cs) : mints t (col0 es :: cs) = some (mintsOf t es, [] :: cs) := by
  rw [mints, bind_eq (leb_app _ 4 rfl (by decide)), bind_eq (get_app (n := 52 * 0) [] _ rfl rfl), bind_eq (leb_app _ 4 rfl (by omega)), bind_eq (many_get [] es (by simp) (by simp) u)]; rfl
omit c in
theorem cb_eq (es cs) : (leb 0 5 >>= many (get 0 52)) (col0 es :: cs) = some ([], (lebE 5 es.length ++ es.flatten) :: cs) := bind_eq (leb_app (x := 0) _ 4 rfl (by decide))
theorem forms_nil (t) : ∀ n (s : List Str), s.getD 1 [] = [] → forms c t n s = some ([], s)
  | 0, _, _ => rfl
  | _ + 1, _, h => if_pos h
/-- The state before any form. -/
structure St (s : LS) (m : MS) (v : ℕ) : Prop where
  e : (∀ z, z ∉ s.names) ∧ s.cur.reverse.flatten = [] ∧ s.purse = (∅, 0) ∧ m.coins = ∅
  pool : m.pool = v ∧ m.hh.length = 32
  len : (∀ a ∈ s.anc, a.2.length = 40) ∧ ∀ (i : ℕ) F, s.files[i]? = some F → FL F
theorem quiet_step {ru : Rules} {m v es an x} (S : St s m v) (br : c.br s.len = c.b0) (l : es.length ≤ 1) (u : ∀ x ∈ es, x.length = 83 ∧ val (x.drop 76) < 2 ^ 51 ∧ val (x.drop 76) ≤ c.b0.sub)
    (t : s.len + 1 < 2 ^ 32 ∧ s.len + c.delay < 2 ^ 25 ∧ c.era (s.len + c.delay) < 1023) (r : 329 ≤ ru.r[9]! ∧ s.ms.length + es.length < ru.r[7]!)
    (h8 : s.anc.head? = some an) (k : [x.r.2.1, x.r.2.2, x.F.nr.1, x.zd].map List.length = [64, 40, 32, 32] ∧ ∀ (i : ℕ) F, x.fs[i]? = some F → FL F) :
    let b := block (s.len + 1) m.hh x (quiet es); let ms := mintsOf s.len es; let s' := s.next c ms [] s.names x (∅, 0)
    ∃ m' q mv, (St s' m' (v + (ms.map (·.v)).sum) ∧ m'.hh = hc 13 (c.b0.bd ++ b.take 196)) ∧ (q.ys = [] ∧ rlog q.cols = none) ∧
      (∀ ch : Chain, ch.len = s.len → ch.add c b = some ⟨s.len + 1, ch.mints ++ ms, ch.forms ++ [], ch.txs ++ [], ch.moves ++ mv⟩) ∧
      ∀ g, nx c g s an ms [] = some x → (s.step c net g b = some (s', q) ∧ q.br = 0) ∧ more c net ru g s s' m b q = .ok m' := by
  intro b ms s'
  have c0 : (col0 es).length = 2 + 83 * es.length := by rcases es with _ | ⟨e, _ | _⟩ <;> simp_all [col0, lebE]
  have sm : ((mintsOf s.len es).map (·.v)).sum ≤ c.b0.sub := by rcases es with _ | ⟨e, _ | _⟩ <;> simp_all [mintsOf]
  have ml : (mintsOf s.len es).length = es.length := by simp [mintsOf]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := block_ok (cs := quiet es) t.1 S.pool.2 k.1 rfl (by simp [quiet]; omega)
  obtain ⟨e1, e2, e4, e5⟩ := S.e
  have h2 : rdBlk c s.len b.length (quiet es) = some ((ms, []), _) := (bind_eq (mints_eq _ l (fun x m => (u x m).1) _)).trans (bind_eq (forms_nil _ _ _ rfl))
  have h3 : (moves c b s.len).run' (quiet es) = some ([], [(s.len + 1, cb0)]) := by
    rw [StateT.run', moves, quiet, bind_eq (cb_eq _ _), b3]; exact congrArg _ (bind_eq (forms_nil _ _ _ rfl))
  refine ⟨⟨hc 13 (c.b0.bd ++ b.take 196), m.pool + ((mintsOf s.len es).map (·.v)).sum, ∅⟩, ⟨c.no (c.br s.len).bd, mintsOf s.len es, [], [], quiet es, []⟩, _,
    ⟨⟨⟨fun z h => e1 z ?_, ?_, rfl, rfl⟩, ⟨by simp [ms, S.pool.1], hc_len _ _⟩, List.forall_mem_cons.2 ⟨(List.cons.inj (List.cons.inj k.1).2).1,
      fun a h => S.len.1 a (List.mem_of_mem_take h)⟩, k.2⟩, rfl⟩, ⟨rfl, rfl⟩, add_of b1 h2 h3, fun g h => ⟨⟨?_, br ▸ no0⟩, ?_⟩⟩
  · simp only [s', LS.next, prune] at h
    split at h
    exacts [Std.HashSet.mem_of_mem_filter h, h]
  · simp only [s', LS.next]
    split
    exacts [rfl, by rw [List.reverse_cons, List.flatten_concat, e2]; rfl]
  · exact step_of (ls := []) b1 h2 rfl (by rcases es with _ | ⟨e, _ | _⟩ <;> simp_all [ms, mintsOf]; omega) rfl rfl h8 h rfl (by simp) (by simp [cover, test]) h3 ⟨rfl, rfl⟩
      (by simp [spend, move1, made, cb0, Move.coins, Move.Ok, e4, br, Option.bind_eq_some_iff]; exact ⟨t.1, by simpa using Int.ofNat_le.2 sm⟩)
  · obtain ⟨-, -, a3, a4⟩ := nx_iff.1 h
    have n0 : (leb 0 5).run' [col0 es] = some 0 := by rw [StateT.run', leb_app _ 4 rfl (by decide)]; rfl
    have f : ((s.ms ++ mintsOf s.len es).filter (·.t + c.delay = s.len)).length < ru.r[7]! := (List.length_filter_le _ _).trans_lt (by simpa [ml] using r.2)
    have le1 : (lebE 5 es.length).length = 1 := by rw [lebE, if_pos (by omega), ExecLedger.le_len]
    have p0 : 0 ≤ m.pool + ((mintsOf s.len es).map (·.v)).sum := by rw [S.pool.1]; omega
    have q : (quiet es).getD 0 [] = col0 es ∧ (quiet es).getD 1 [] = [] ∧ (quiet es).all (·.length < 2 ^ 28) := ⟨rfl, rfl, by simp [quiet]; omega⟩
    have bl : b.length ≤ ru.r[9]! := b2.2.trans (by simp [quiet]; omega)
    have z : es.length - 1 = 0 ∧ es.length ≤ 1024 ∧ 2 + 83 * es.length = 1 + 52 * 0 + 1 + 83 * es.length := by omega
    simp only [more, need, s', LS.next, br, b, b3, b4, b5, b6, b7, b8, b9, body, q, n0, ml, c0, le1, a3, a4, f, t, bl, sm, p0, z, e5, show (lebE 5 0).length = 1 from rfl, Option.getD_some,
      decide_true, and_self, if_true, bind, Except.bind, pure, Except.pure, List.zip_nil_left, List.forIn_nil, List.flatMap_nil, List.map_nil, List.sum_nil, add_zero, Nat.zero_le, or_true,
      chunks, List.mapM_nil, List.zipIdx_nil, mul_zero, List.head?_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, if_false]
end ByteValidator.LedgerBytes
