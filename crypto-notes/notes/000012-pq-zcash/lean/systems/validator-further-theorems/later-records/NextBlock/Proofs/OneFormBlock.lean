import NextBlock.Proofs.MintPurse
import Validator.ValidatorProofs.Glue
/-! The rules take a block with one form and no clear part. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LedgerBytes
open ExecLedger CallFormat
theorem loop_ok {α β γ : Type} {f : α → β → Except String (ForInStep β)} {k : β → Except String γ} (I : ℕ → β → Prop) : ∀ (l : List α) n b, I n b →
    (∀ a ∈ l, ∀ n b, I n b → ∃ b', f a b = .ok (.yield b') ∧ I (n + 1) b') → (∀ b, I (n + l.length) b → ∃ r, k b = .ok r) → ∃ r, (forIn l b f >>= k) = .ok r
  | [], _, b, i, _, e => e b i
  | a :: l, n, b, i, h, e => by
    obtain ⟨b', u, v⟩ := h a (.head _) n b i
    rw [List.forIn_cons, u]
    exact loop_ok I l (n + 1) b' v (fun a m => h a (.tail _ m)) fun b j => e b (by rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm])
theorem at_len (c t) {x : Nx} (k : [x.r.2.1, x.r.2.2, x.F.nr.1, x.zd].map List.length = [64, 40, 32, 32]) : let y := x.at c t
    [y.r.2.1, y.r.2.2, y.F.nr.1, y.zd].map List.length = [64, 40, 32, 32] := by simp only [Nx.at]; split <;> simp_all
theorem size_fold {α : Type} (f : α → ℕ) (v : Std.HashMap ℕ ℕ → α → ℕ) : ∀ (l : List α) (a : Std.HashMap ℕ ℕ), (l.foldl (fun a x => a.insert (f x) (v a x)) a).size ≤ a.size + l.length
  | [], _ => le_rfl
  | _ :: l, a => (size_fold f v l _).trans (by have := @Std.HashMap.size_insert_le _ _ _ _ a _ _; rw [List.length_cons, Nat.add_comm l.length, ← Nat.add_assoc]; exact Nat.add_le_add_right this _)
attribute [local irreducible] H hc block tq grow shut zid name fmd climb ByteValidator.dig piece cd in
set_option maxHeartbeats 800000 in
theorem more_pass {c : Cfg} {net : Net} {ru : Rules} {g : Log} {s : LS} {m : MS} {f : Form} {R K N br nm x an ll es} {p : Purse × ℤ} {cs : List Str} {xs : List Stmt} {st sl : Str}
    (en : Raw es ∧ 0 < c.delay ∧ es.length - 1 = 0 ∧ worth es ≤ (c.br s.len).sub) (hx : nx c g s an [] [f] = some x) (k : [x.r.2.1, x.r.2.2, x.F.nr.1, x.zd].map List.length = [64, 40, 32, 32]) (hh : m.hh.length = 32)
    (cl : cs.length = 12 ∧ (∀ y ∈ cs, y.length < 2 ^ 28) ∧ cs.getD 0 [] = col0 es ∧ cs.getD 1 [] = piece f ∧ 244 + (cs.map List.length).sum ≤ ru.r[9]!)
    (z : f.ex = 0 ∧ f.tl = 0 ∧ f.vbal = 0 ∧ (∀ y ∈ f.pl, y < 2 ^ 19) ∧ f.w < 2 ^ 71 ∧ f.l % 2 ^ 15 = f.w % 2 ^ 15 ∧ f.fee ≤ m.pool)
    (r : let lo := min ((f.n + 1) / 2) (c.br s.len).rs; lo ≤ R ∧ R ≤ (f.n + 1) / 2 ∧ ¬ (f.w / 2 ^ 66 % 4 = 3 ∧ f.n < 5 ∧ R = lo))
    (t : s.len + 1 < 2 ^ 32 ∧ s.len + c.delay < 2 ^ 25 ∧ c.era (s.len + c.delay) < 1023 ∧ ∀ (e : ℕ) F, s.files[e]? = some F → F.N ≤ N)
    (u : xs.length = (f.n + 1) / 2 ∧ xs ≠ [] ∧ ∀ y ∈ xs, y.step < (net.steps.getD br []).length ∧ (y.recs.map ntops).sum ≤ 342 * K)
    (q : let R := fun i => ru.r[i]!; let C := (f.n + 1) / 2; let T := 342 * K
      R 5 * ((piece f).length + 32 * C + 62 * f.n + 32 * f.nf.length + st.length + f.pl.sum) ≤ f.fee ∧ (s.ms.filter (·.t + c.delay = s.len)).length + f.n < R 7 ∧
      (C ≤ R 10 ∧ 0 < R 11 ∧ C ≤ R 12 ∧ C ≤ R 15 ∧ C < 2048) ∧ C * (R 21 + R 22 + R 23 + R 24 + R 27 + R 28 + cd T (R 25) + cd T (R 29) + cd T (R 30)) +
        (R 26 + cd (N * (R 36 + R 37)) (1000 * c.lag)) ≤ R 14) :
    ∃ m', more c net ru g s (s.next c (mintsOf s.len es) [f] nm x p) m (block (s.len + 1) m.hh (x.at c s.len) cs) ⟨br, mintsOf s.len es, [⟨f, [], xs⟩], [⟨R, [], [], [], st, ll⟩], cs, [(xs, sl)]⟩ = .ok m' := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := block_ok (cs := cs) t.1 hh (at_len c s.len k) cl.1 cl.2.1
  obtain ⟨-, -, a3, a4⟩ := nx_iff.1 hx
  dsimp only at r q
  have n0 : (leb 0 5).run' [col0 es] = some 0 := rfl
  obtain ⟨-, m1, m2, c0, -⟩ := mints_ok en.1 (t := s.len) (by omega)
  have ca : cs.all (·.length < 2 ^ 28) := by simpa using cl.2.1
  have pa : f.pl.all (· < 2 ^ 19) := by simpa using z.2.2.2.1
  have bl : _ ≤ ru.cap c s.len := b2.2.trans (cl.2.2.2.2.trans (Nat.le_add_right ..))
  have hs : (xs.headD default).step < (net.steps.getD br []).length := by
    cases xs with
    | nil => exact (u.2.1 rfl).elim
    | cons a l => exact (u.2.2 a (.head _)).1
  have n1 : xs.length ≤ ru.r[15]! ∧ xs.length < 2 ^ 14 ∧ 1 ≤ ru.r[11]! := by omega
  have fr := Nat.add_le_add en.2.2.2 q.1
  generalize block _ _ _ _ = b at *
  simp only [Nx.at] at b5 b6 b7
  simp only [more, need, LS.next, m1, m2, en.1.1, en.2.2.1, due_eq en.2.1, Nat.sub_self, Option.map_some, List.head?_cons, b3, b4, b5, b6, b7, b8, b9, body, cl.2.2.1, cl.2.2.2.1, ca, pa, n0, bl, Option.getD_some, List.zip_cons_cons, List.zip_nil_left, List.forIn_cons,
    List.forIn_nil, z, r, t, hs, a3, a4, List.append_nil, n1, u.2.1, q, c0, ne_eq, not_true, not_false_iff, if_true, if_false, and_self, true_or, or_true, List.getD_nil, chunks,
    List.length_nil, List.length_singleton, List.map_nil, List.sum_nil, List.mapM_nil, List.zipIdx_nil, pure_bind, List.flatMap_singleton, Nat.add_zero, Nat.zero_add, List.map_cons, List.sum_cons,
    show (lebE 5 0).length = 1 from rfl, Nat.mul_zero, Nat.zero_le, Fin.val_zero, Nat.reduceEqDiff, Nat.two_pow_pos, Nat.zero_sub, fr, List.isEmpty_cons, Bool.not_false, bind_assoc]
  simp only [decide_true, if_true, pure_bind, decide_eq_true (show 0 ≤ m.pool + (worth es : ℕ) - (0 + f.fee) by omega)]
  generalize hn : List.foldl _ _ xs = n
  have sz : (n.toList.filter (2 < ·.2)).length ≤ (f.n + 1) / 2 := (List.length_filter_le _ _).trans (by
    rw [Std.HashMap.length_toList, ← hn]; exact (size_fold ..).trans (by simp [u.1]))
  generalize (n.toList.filter _).length = j at sz
  refine loop_ok (fun i (b : ℕ × ℕ × Std.HashMap ℕ ℕ × Std.HashSet (ℕ × ℕ)) => b.1 ≤ ru.r[21]! * ((f.n + 1) / 2) + ru.r[22]! * R + ru.r[26]! + ru.r[27]! * j + i * (ru.r[23]! + ru.r[24]! + ru.r[28]! +
    cd (342 * K) ru.r[25]! + cd (342 * K) ru.r[29]! + cd (342 * K) ru.r[30]!) ∧ b.2.1 ≤ i ∧ ∀ e, b.2.2.1.getD e 0 ≤ 342 * K) xs 0 _ ⟨Nat.le_add_right .., le_rfl, by simp⟩
    (fun a w i b ⟨i1, i2, i3⟩ => ?_) fun b ⟨i1, i2, _⟩ => ?_
  · have T := (u.2.2 a w).2
    have i4 : ∀ e, (b.2.2.1.insert a.e (a.recs.map ntops).sum).getD e 0 ≤ 342 * K := fun e => by rw [Std.HashMap.getD_insert]; split; exacts [T, i3 e]
    have := cd_le (b := ru.r[29]!) T; have := cd_le (b := ru.r[30]!) (i3 a.e); have := cd_le (b := ru.r[30]!) (i4 a.e)
    have := cd_le (b := ru.r[25]!) (i3 a.e); have := cd_le (b := ru.r[25]!) (i4 a.e)
    generalize n.getD _ _ = y
    generalize (2 * a.step + _, a.e) = v
    split_ifs <;> exact ⟨_, rfl, by rw [Nat.succ_mul]; dsimp only; omega, by dsimp only; omega, ‹_›⟩
  · have y : s.files[c.era s.len]?.elim 0 (·.N) ≤ N := by cases i : s.files[c.era s.len]?; exacts [Nat.zero_le _, t.2.2.2 _ _ i]
    have := cd_le (b := 1000 * c.lag) (Nat.mul_le_mul_right (ru.r[36]! + ru.r[37]!) y)
    have a1 := Nat.mul_le_mul_left ru.r[22]! r.2.1
    have a2 := Nat.mul_le_mul_left ru.r[27]! sz
    have a3 := q.2.2.2
    rw [Nat.zero_add, u.1] at i1 i2
    generalize (f.n + 1) / 2 = C at *
    generalize cd (N * _) _ = d at *
    generalize cd (_ * (ru.r[36]! + _)) _ = d' at *
    simp only [Nat.add_mul, Nat.mul_comm C] at i1 a3
    rw [decide_eq_true (by omega : b.2.1 ≤ _), decide_eq_true (by omega : b.1 + d' ≤ _), decide_eq_true (by omega : b.1 ≤ _)]
    split <;> exact ⟨_, rfl⟩
end ByteValidator.LedgerBytes
#print axioms ByteValidator.LedgerBytes.more_pass
