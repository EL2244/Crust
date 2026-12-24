import ClearCoins.Proofs.GrabParts
import NextBlock.Proofs.StateInvariant
import NextBlock.Proofs.FormReadBack
/-! V's readers and the specification's readers see the same columns. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LedgerBytes
open ExecLedger
variable {α β : Type} {j k n : ℕ} {s s' : List Str}
theorem bind_inv {p : Rd α} {f : α → Rd β} {z} (h : (p >>= f) s = some z) : ∃ a t, p s = some (a, t) ∧ f a t = some z := let ⟨⟨a, t⟩, h⟩ := Option.bind_eq_some_iff.1 h; ⟨a, t, h⟩
theorem get_inv {a} (h : get k n s = some (a, s')) : ∃ r, s.getD k [] = a ++ r ∧ a.length = n ∧ s' = s.set k r := by
  obtain ⟨l, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h; exact ⟨_, (List.take_append_drop _ _).symm, l, rfl⟩
theorem num_inv {x} (h : num k 1 s = some (x, s')) : ∃ r, s.getD k [] = le 1 x ++ r ∧ x < 256 ^ 1 ∧ s' = s.set k r := by
  obtain ⟨⟨a, _⟩, e, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r, u, l, v⟩ := get_inv e
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 l
  exact ⟨r, u.trans (by simp [le, val]), l ▸ ExecLedger.val_lt _, v⟩
theorem col_set (h : k < s.length) (r) : (s.set k r).getD k [] = r := by simp [h]
theorem col_ne (h : k ≠ j) (r) : (s.set k r).getD j [] = s.getD j [] := by simp [List.getElem?_set_ne h]
theorem leb_inv : ∀ {f x} {s s' : List Str}, k < s.length → leb k f s = some (x, s') → ∃ a r, s.getD k [] = a ++ r ∧ s' = s.set k r ∧ (lebE f x).length ≤ a.length ∧
    ∀ t : List Str, k < t.length → t.getD k [] = a ++ r → leb k f t = some (x, t.set k r)
  | f + 1, x, s, s', l, h => by
    obtain ⟨y, _, e, h⟩ := bind_inv h
    obtain ⟨r, u, v, rfl⟩ := num_inv e
    split at h
    · cases h
      exact ⟨_, r, u, rfl, by rw [lebE, if_pos ‹_›], fun t _ w => Num x w v (by rw [if_pos ‹_›]; rfl)⟩
    · obtain ⟨z, _, e, ⟨⟩⟩ := bind_inv h
      obtain ⟨a, q, a1, rfl, a3, a4⟩ := leb_inv (by simpa) e
      rw [col_set l] at a1
      refine ⟨le 1 y ++ a, q, by rw [u, a1, List.append_assoc], List.set_set .., ?_, fun t m w => Num y (w.trans (List.append_assoc ..)) v ?_⟩
      · rw [lebE, show (y - 128 + 128 * z) / 128 = z by omega]; split <;> simp; omega
      · rw [if_neg ‹_›, bind_eq (a4 _ (by simpa) (col_set m _)), List.set_set]; rfl
/-- p neither reads nor changes column j. -/
def Off (j : ℕ) (p : Rd α) : Prop := ∀ s a t, p s = some (a, t) → (t.length = s.length ∧ t.getD j [] = s.getD j []) ∧ ∀ x, p (s.set j x) = some (a, t.set j x)
theorem Off.pure (a : α) : Off j (pure a) := by rintro _ _ _ ⟨⟩; exact ⟨⟨rfl, rfl⟩, fun _ => rfl⟩
theorem Off.fail : Off j (failure : Rd α) := nofun
theorem Off.bind {p : Rd α} {f : α → Rd β} (h : Off j p) (e : ∀ a, Off j (f a)) : Off j (p >>= f) := fun s b t x => by
  obtain ⟨a, u, y, z⟩ := bind_inv x
  exact ⟨⟨(e a u b t z).1.1.trans (h s a u y).1.1, (e a u b t z).1.2.trans (h s a u y).1.2⟩, fun v => (bind_eq ((h s a u y).2 v)).trans ((e a u b t z).2 v)⟩
theorem Off.get (h : k ≠ j) : Off j (get k n) := fun s a t e => by
  obtain ⟨r, u, l, rfl⟩ := get_inv e
  exact ⟨⟨List.length_set, col_ne h r⟩, fun x => by rw [get_app a r ((col_ne h.symm x).trans u) l, List.set_comm _ _ h]⟩
theorem Off.num (h : k ≠ j) : Off j (num k n) := (Off.get h).bind fun _ => .pure _
theorem Off.leb (h : k ≠ j) : ∀ f, Off j (leb k f)
  | 0 => .fail
  | f + 1 => (Off.num h).bind fun _ => by split; exacts [.pure _, (Off.leb h f).bind fun _ => .pure _]
theorem Off.many {p : Rd α} (h : Off j p) : ∀ n, Off j (many p n)
  | 0 => .pure _
  | n + 1 => h.bind fun _ => (h.many n).bind fun _ => .pure _
theorem Off.mapM {f : α → Rd β} (h : ∀ a, Off j (f a)) : ∀ l : List α, Off j (l.mapM f)
  | [] => .pure _
  | a :: l => by rw [List.mapM_cons]; exact (h a).bind fun _ => (Off.mapM h l).bind fun _ => .pure _
macro "off" : tactic => `(tactic| repeat' first | exact .pure _ | exact .fail | exact .get (by omega) | exact .num (by omega) | exact .leb (by omega) _ | refine .many ?_ _ | refine .mapM (fun _ => ?_) _ | refine .bind ?_ fun _ => ?_ | split)
variable {c : Cfg}
attribute [local irreducible] ByteValidator.get num leb many Off List.mapM
theorem off_forms (h : j = 0 ∨ 4 < j) (t) : ∀ n, Off j (forms c t n)
  | 0 => .pure _
  | n + 1 => by
    have : Off j (return (← form c t) :: (← forms c t n)) := .bind (by unfold form; dsimp only; off) fun _ => (off_forms h t n).bind fun _ => .pure _
    unfold Off at this ⊢
    intro s a u e
    simp only [forms, col_ne (by omega : j ≠ 1)] at e ⊢
    split at e <;> rename_i v <;> simp only [v, if_true, if_false]
    exacts [by cases e; exact ⟨⟨rfl, rfl⟩, fun _ => rfl⟩, this s a u e]
theorem Off.use {p : Rd α} {a} (h : Off j p) (e : p s = some (a, s')) : (s'.length = s.length ∧ s'.getD j [] = s.getD j []) ∧ ∀ x, p (s.set j x) = some (a, s'.set j x) := by
  unfold Off at h; exact h _ _ _ e
theorem chunks_ok (w) : ∀ n (s : Str), s.length = w * n → (chunks w n s).flatten = s ∧ (chunks w n s).length = n ∧ (∀ y ∈ chunks w n s, y.length = w) ∧ ∀ r, chunks w n (s ++ r) = chunks w n s
  | 0, s, l => ⟨(List.length_eq_zero_iff.1 l).symm, rfl, nofun, fun _ => rfl⟩
  | n + 1, s, l => by
    rw [Nat.mul_succ] at l
    obtain ⟨a, b, d, e⟩ := chunks_ok w n (s.drop w) (by simp; omega)
    simp only [chunks, List.flatten_cons, a, List.take_append_drop, List.length_cons, b, List.forall_mem_cons, List.take_append_of_le_length (by omega : w ≤ s.length),
      List.drop_append_of_le_length (by omega : w ≤ s.length), e, true_and, implies_true, and_true]
    exact ⟨by simp; omega, d⟩
theorem many_inv {w} : ∀ {n l} {s s' : List Str}, k < s.length → many (get k w) n s = some (l, s') → ∃ r, s' = s.set k r ∧ (s.getD k []).length = w * n + r.length
  | 0, _, s, _, h, e => by rw [many] at e; cases e; exact ⟨s.getD k [], by simp [h], by simp⟩
  | n + 1, _, s, _, h, e => by
    rw [many] at e
    obtain ⟨_, _, a, e⟩ := bind_inv e
    obtain ⟨_, _, b, ⟨⟩⟩ := bind_inv e
    obtain ⟨r, u, l, rfl⟩ := get_inv a
    obtain ⟨q, rfl, v⟩ := many_inv (by simpa) b
    rw [col_set h] at v
    exact ⟨q, List.set_set .., by rw [u, List.length_append, Nat.mul_succ]; omega⟩
/-- One form, read three ways from one column 7. -/
theorem one_form {f : Form} {x z} {s2 s2' s3 : List Str} (l : s.length = 12 ∧ s2.length = 12 ∧ s3.length = 12) (e : s2.getD 7 [] = s.getD 7 [] ∧ s3.getD 7 [] = s.getD 7 [])
    (h : ext c f s = some (x, s')) (u : f.clear c s2 = some (z, s2')) : let ni := (idsOf x.tp).length
    (∃ t, f.ev s3 = some ((f.n, x.ev), t) ∧ (s'.length = 12 ∧ s2'.length = 12 ∧ t.length = 12) ∧ s2'.getD 7 [] = s'.getD 7 [] ∧ t.getD 7 [] = s'.getD 7 []) ∧
    s.getD 11 [] = x.sig ++ s'.getD 11 [] ∧ z.1.vbal = f.vbal ∧ (ni < 256 ∧ (f.tl = 0 → ni = 0)) ∧ (x.sig.length = if (x.tp.getD 0 0).1 = 2 then 17088 else 0) ∧
    x.ev.length = (if (x.tp.getD 0 0).1 = 1 then 164 else if (x.tp.getD 0 0).1 = 0 then 0 else 64) + 64 * ni ∧
    z.2 = ⟨[z.1.txc, z.1.tpc], idsOf x.tp, chunks 52 (x.tp.getD (2 + 38 * ni) 0).1 (x.tp.drop (3 + 38 * ni))⟩ := by
  obtain ⟨ps, t2, p, u⟩ := bind_inv u
  obtain ⟨⟨p1, p2⟩, -⟩ := Off.use (j := 7) (by off) p
  have g0 : ∀ t : List Str, t.length = 12 → get 7 0 t = some ([], t) := fun t l => (get_app [] _ rfl rfl).trans (by simp [l])
  have tl : ∀ {tp ev sg R N} {t : List Str}, (f.pl.mapM (fun x => do let tl ← get 5 (min 20 x); let r ← get 6 (x - 20); pure (le 4 x ++ fmd x (r ++ tl))) >>= fun ll => get 8 N >>= fun a =>
      pure (Ext.mk R tp ev sg a ll) : Rd _) t = some (x, s') → (x.tp = tp ∧ x.ev = ev ∧ x.sig = sg) ∧ s'.length = t.length ∧ s'.getD 7 [] = t.getD 7 [] ∧ s'.getD 11 [] = t.getD 11 [] := fun h =>
    ⟨by obtain ⟨_, _, -, h⟩ := bind_inv h; obtain ⟨_, _, -, ⟨⟩⟩ := bind_inv h; exact ⟨rfl, rfl, rfl⟩, (Off.use (j := 7) (by off) h).1.1, (Off.use (by off) h).1.2, (Off.use (by off) h).1.2⟩
  unfold ext at h
  unfold Form.ev
  by_cases v : f.tl = 0
  · simp only [v, if_true, pure_bind, Nat.zero_min, num0, many] at h u ⊢
    obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := tl h
    cases (bind_eq (g0 _ (p1.trans l.2.1))).symm.trans u
    rw [a1, a2, a3, b2, b3]
    exact ⟨⟨s3, (bind_eq (g0 _ l.2.2)).trans ((bind_eq (g0 _ l.2.2)).trans (bind_eq (g0 _ l.2.2))), by omega, p2.trans e.1, e.2⟩, rfl, rfl, ⟨by decide, fun _ => rfl⟩, rfl, rfl, rfl⟩
  simp only [v, if_false, pure_bind, show min f.tl 1 = 1 by omega, bind_assoc] at h u ⊢
  have q : ∀ {t : List Str} r, t.length = 12 → (t.set 7 r).getD 7 [] = r := fun r l => col_set (by omega) r
  obtain ⟨ro, _, a, h⟩ := bind_inv h; obtain ⟨_, c1, d1, rfl⟩ := num_inv a
  obtain ⟨m, _, a, h⟩ := bind_inv h; obtain ⟨_, c2, d2, rfl⟩ := num_inv a
  obtain ⟨i, _, a, h⟩ := bind_inv h; obtain ⟨_, c3, d3, rfl⟩ := get_inv a
  obtain ⟨o, _, a, h⟩ := bind_inv h; obtain ⟨_, c4, d4, rfl⟩ := num_inv a
  obtain ⟨y, _, a, h⟩ := bind_inv h; obtain ⟨_, c5, d5, rfl⟩ := get_inv a
  obtain ⟨ev, _, a, h⟩ := bind_inv h; obtain ⟨r, c6, d6, rfl⟩ := get_inv a
  obtain ⟨sg, _, a, h⟩ := bind_inv h; obtain ⟨_, c7, d7, rfl⟩ := get_inv a
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := tl h
  simp only [List.set_set, List.length_set, q _ l.1, col_ne (by decide : 7 ≠ 11), col_ne (by decide : 11 ≠ 7)] at c2 c3 c4 c5 c6 c7 b1 b2 b3
  rw [col_set (by simp [l])] at b3
  subst c2 c3 c4 c5 c6
  have k1 := chunks_ok 38 m i d3; have k2 := chunks_ok 52 o y d5
  have l2 := p1.trans l.2.1
  cases (Num ro (p2.trans (e.1.trans c1)) d1 <| Num m (q _ l2) d2 <| Many _ _ (by simp [l2]) ((q _ (by simp [l2])).trans (by rw [k1.1])) k1.2.1 k1.2.2.1 <| Num o (q _ (by simp [l2])) d4 <|
    Many _ _ (by simp [l2]) ((q _ (by simp [l2])).trans (by rw [k2.1])) k2.2.1 k2.2.2.1 <| Get ev r (q _ (by simp [l2])) (by rw [k1.2.1]; exact d6) rfl).symm.trans u
  have t0 : x.tp = .ofNat _ ro :: .ofNat _ m :: (i ++ .ofNat _ o :: y) := by simp [a1, le]
  have t1 : idsOf x.tp = chunks 38 m i := by rw [t0, idsOf, List.getD_cons_succ, List.getD_cons_zero, Fin.val_ofNat, Nat.mod_eq_of_lt (show m < 256 from d2)]; exact k1.2.2.2 _
  rw [t1, k1.2.1, a2, a3, b2, b3, t0, add_comm 2, add_comm 3, ← d3]
  refine ⟨⟨_, Num ro (e.2.trans c1) d1 <| Num m (q _ l.2.2) d2 <| Get i _ (q _ (by simp [l])) d3 <| Num o (q _ (by simp [l])) d4 <| Get y _ (q _ (by simp [l])) d5 <|
    Get ev r (q _ (by simp [l])) d6 rfl, by simp [l, l2, b1], q _ (by simp [l2]), q _ (by simp [l])⟩, c7, rfl, ⟨d2, nofun⟩, by rw [List.getD_cons_zero, Fin.val_ofNat, Nat.mod_eq_of_lt (show ro < 256 from d1), d7],
    by rw [List.getD_cons_zero, Fin.val_ofNat, Nat.mod_eq_of_lt (show ro < 256 from d1), d6], ?_⟩
  simp [Nat.mod_eq_of_lt (show o < 256 from d4)]
theorem mine_inv {net g} {v : LS} {f x y} (e : mine c net g v f x = some y) : y.f = f ∧ y.ids = idsOf x.tp ∧ y.st.headD default ∈ y.st ∧ f.as[0]? = some (y.st.headD default).a := by
  have B := @Option.bind_eq_some_iff
  obtain ⟨_, o, e⟩ := B.1 e; obtain ⟨_, -, e⟩ := B.1 e; obtain ⟨_, -, e⟩ := B.1 e; obtain ⟨_, -, e⟩ := B.1 e; obtain ⟨_, -, e⟩ := B.1 e
  obtain ⟨_, -, e⟩ := B.1 e; obtain ⟨_, -, e⟩ := B.1 e; obtain ⟨_, -, ⟨⟩⟩ := B.1 e
  have o := (test_eq.1 o).1; have := o.nums; have := o.len.1
  obtain ⟨m, u⟩ : ∃ m, (f.n + 1) / 2 = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  simp only [u, List.range_succ_eq_map, List.map_cons, List.headD_cons, List.mem_cons, true_or, true_and, Core.grp]
  rw [List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem]
theorem all_forms {net g} {v : LS} {b : Str} {cs} (hc : cols b = some cs) : ∀ {fs xs ys zs} {s s' s2 s2' s3 : List Str}, s.length = 12 ∧ s2.length = 12 ∧ s3.length = 12 → s2.getD 7 [] = s.getD 7 [] ∧ s3.getD 7 [] = s.getD 7 [] →
    (∃ i, s.getD 11 [] = (cs.getD 11 []).drop (17088 * i)) → (List.mapM (ext c) fs : Rd _) s = some (xs, s') → (List.mapM (·.clear c) fs : Rd _) s2 = some (zs, s2') → mines c net g v fs xs = some ys → signsB ys (fs.zip (zs.map Prod.fst)) →
    (fs.zip (zs.map Prod.fst)).length = (zs.map Prod.snd).length ∧ (∃ t, (fs.mapM Form.ev : Rd _) s3 = some ((ys.zip xs).map fun y => (y.1.f.n, y.2.ev), t)) ∧
    List.Forall₂ (Seen b) (ys.zip xs) ((fs.zip (zs.map Prod.fst)).zip (zs.map Prod.snd))
  | [], _, _, _, _, _, _, _, _, _, _, _, h, u, m, _ => by
    rw [List.mapM_nil] at h u ⊢; cases h; cases u; cases m; exact ⟨rfl, ⟨_, rfl⟩, .nil⟩
  | f :: fs, _, _, _, _, _, _, _, _, l, e, ⟨j, i⟩, h, u, m, q => by
    rw [List.mapM_cons] at h u ⊢
    obtain ⟨x, _, h1, h2⟩ := bind_inv h; obtain ⟨_, _, h', ⟨⟩⟩ := bind_inv h2
    obtain ⟨z, _, u1, u2⟩ := bind_inv u; obtain ⟨_, _, u', ⟨⟩⟩ := bind_inv u2
    obtain ⟨y, m1, m2⟩ := Option.bind_eq_some_iff.1 m
    obtain ⟨_, m', rfl⟩ := Option.map_eq_some_iff.1 m2
    obtain ⟨⟨t, a1, a2, a3⟩, a4, a5, a6, a8, a7⟩ := one_form l e h1 u1
    obtain ⟨rfl, b2, b3, b4⟩ := mine_inv m1
    simp only [List.map_cons, List.zip_cons_cons, signsB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at q ⊢
    rw [a4] at i
    obtain ⟨d1, ⟨_, d2⟩, d3⟩ := all_forms hc a2 a3 ⟨j + x.sig.length / 17088, by
      rw [mul_add, ← List.drop_drop, ← i, List.drop_left' (by split at a8 <;> omega)]⟩ h' u' m' q.2
    exact ⟨congrArg _ d1, ⟨_, (bind_eq a1).trans (bind_eq d2)⟩, .cons ⟨⟨rfl, a5, (q.1.2 _ b3).1.symm, b4⟩, b2 ▸ a6, fun r => ⟨cs, hc, j, by rw [sub, ← i, List.take_left' (a8.trans (if_pos r))]⟩, b2 ▸ a7⟩ d3⟩
end LedgerBytes
open LedgerBytes ExecLedger
attribute [local irreducible] ByteValidator.get num leb many Off List.mapM in
theorem colsI : ColsI := fun c net g s s' b k h => by
  have B := @Option.bind_eq_some_iff
  obtain ⟨cs, hc, h⟩ := B.1 h; obtain ⟨⟨⟨ms, fs⟩, r0⟩, hu, h⟩ := B.1 h; obtain ⟨⟨xs, r1⟩, hx, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨ys, hz, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨⟨_, r2⟩, hw, h⟩ := B.1 h; obtain ⟨_, he, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨l, hv, h⟩ := B.1 h; obtain ⟨_, hs, h⟩ := B.1 h; obtain ⟨_, -, ⟨⟩⟩ := B.1 h
  clear h B
  obtain ⟨⟨cs, _⟩, c1, rfl⟩ := Option.map_eq_some_iff.1 hc
  dsimp only at *
  have n := many_len c1
  have z : 0 < cs.length := by omega
  obtain ⟨_, _, a, hu⟩ := bind_inv hu; obtain ⟨_, _, hf, ⟨⟩⟩ := bind_inv hu
  obtain ⟨nc, _, a1, a⟩ := bind_inv a; obtain ⟨cb, _, a2, a⟩ := bind_inv a; obtain ⟨nm, _, a3, a⟩ := bind_inv a; obtain ⟨es, _, a4, ⟨⟩⟩ := bind_inv a
  obtain ⟨p1, _, b1, rfl, d1, e1⟩ := leb_inv z a1
  obtain ⟨_, b2, d2, rfl⟩ := get_inv a2
  obtain ⟨p2, _, b3, rfl, d3, -⟩ := leb_inv (by simpa) a3
  obtain ⟨q, rfl, b4⟩ := many_inv (by simpa) a4
  simp only [List.set_set, col_set z] at b2 b3 b4 hf
  subst b2 b3
  have f0 := (off_forms (.inl rfl) _ _).use hf; have f7 := ((off_forms (j := 7) (by omega) _ _).use hf).1.2; have f11 := ((off_forms (j := 11) (by omega) _ _).use hf).1.2
  simp only [List.set_set, col_set z, List.length_set, col_ne (by decide : 0 ≠ 7), col_ne (by decide : 0 ≠ 11)] at f0 f7 f11
  have q0 : r2.getD 0 [] = q := by
    refine Eq.trans ?_ ((Off.use (j := 0) (by unfold ext; dsimp only; off) hx).1.2.trans f0.1.2)
    split at hw
    exacts [(by cases hw; rfl), by unfold rlog at hw; exact (Off.use (by dsimp only; off) hw).1.2]
  obtain rfl : [] = q := by rw [← q0, List.getD_eq_getElem?_getD]; cases u : r2[0]?; exacts [rfl, (test_eq.1 he _ (List.mem_of_getElem? ((List.getElem?_take_of_lt (by decide)).trans u))).symm]
  have k1 := chunks_ok 52 nc cb d2
  rw [show ((leb 0 5).run' [cs.getD 0 []]).getD 0 = nc by rw [StateT.run', e1 [cs.getD 0 []] Nat.one_pos b1]; rfl, b1, hc]
  intro w
  simp only [List.length_map, List.length_zipIdx, many_len a4, List.length_append, List.length_nil] at w b4
  rw [sub, List.drop_left' (by omega), List.take_left' d2]
  obtain ⟨⟨_, _⟩, v, ⟨⟩⟩ := Option.map_eq_some_iff.1 hv
  have m1 := fun r => many_get r (chunks 52 nc cb) (by simpa using z) ((col_set z _).trans (congrArg (· ++ r) k1.1.symm)) k1.2.2.1
  rw [k1.2.1] at m1
  rw [moves, bind_eq ((bind_eq a1).trans (m1 _)), List.set_set, bind_eq (f0.2 _)] at v
  obtain ⟨zs, _, v1, ⟨⟩⟩ := bind_inv v
  have f1 := f0.2 (cs.getD 0 [])
  rw [show cs.set 0 (cs.getD 0 []) = cs by simp [z]] at f1
  obtain ⟨g1, ⟨_, g2⟩, g3⟩ := all_forms hc (s3 := r0.set 0 (cs.getD 0 [])) (by simp [f0.1.1, n]) ⟨col_ne (by decide) _, col_ne (by decide) _⟩
    ⟨0, f11⟩ hx v1 hz (test_eq.1 hs).2
  refine ⟨_, _, hv.trans ?_, g1, congrArg (Option.map Prod.fst) ((bind_eq f1).trans g2), g3⟩
  rw [base, k1.1, k1.2.1, tqc, d2, mul_comm 3]
end ByteValidator
#print axioms ByteValidator.colsI
