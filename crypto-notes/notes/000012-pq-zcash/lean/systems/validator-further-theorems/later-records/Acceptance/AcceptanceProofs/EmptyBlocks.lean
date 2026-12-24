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
    (h10 : (if ys.isEmpty then some ([], r1) else rlog r1) = some w) (h11 : ∀ x ∈ w.2.take 11, x = []) (h12 : cover (ys.flatMap (·.st)).toArray w.1 = some ls)
    (h13 : (moves c b s.len).run' cs = some l) (h7 : ys.flatMap (·.ids) = l.2.flatMap (·.2.ids) ∧ signsB ys l.1)
    (h14 : spend c s (part cs l.1) l.2 ms fs = some p) : s.step c net g b = some (s.next c ms fs nm x p, ⟨c.no (c.br s.len).bd, ms, ys, xs, cs, ls⟩) := by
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
theorem mints_eq (t) {es : List Str} (l : es.length ≤ 1024) (u : ∀ x ∈ es, x.length = 83) (cs) : mints t (col0 es :: cs) = some (mintsOf t es, [] :: cs) := by
  rw [mints, bind_eq (leb_app _ 4 rfl (by decide)), bind_eq (get_app (n := 52 * 0) [] _ rfl rfl), bind_eq (leb_app _ 4 rfl (by omega)), bind_eq (many_get [] es (by simp) (by simp) u)]; rfl
omit c in
theorem cb_eq (es cs) : (leb 0 5 >>= many (get 0 52)) (col0 es :: cs) = some ([], (lebE 5 es.length ++ es.flatten) :: cs) := bind_eq (leb_app (x := 0) _ 4 rfl (by decide))
theorem forms_nil (t) : ∀ n (s : List Str), s.getD 1 [] = [] → forms c t n s = some ([], s)
  | 0, _, _ => rfl
  | _ + 1, _, h => if_pos h
end ByteValidator.LedgerBytes
