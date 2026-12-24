import Hiding.Code.SealLists
import Hiding.Proofs.LaxParts
import Acceptance.AcceptanceProofs.EmptyBlocks
/-! Only sealV reads the seals' bytes. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LaxLedger
open ExecLedger LedgerBytes
attribute [local irreducible] H hc tq grow shut zid
variable {α β : Type} {c : Cfg}
/-- p does not read column 10. -/
def Blind (p : Rd α) : Prop := ∀ y s a s', p s = some (a, s') → s'.length = s.length ∧ p (s.set 10 y) = some (a, s'.set 10 y)
theorem Blind.pure (a : α) : Blind (pure a) := by rintro _ _ _ _ ⟨⟩; exact ⟨rfl, rfl⟩
theorem Blind.bind {p : Rd α} {f : α → Rd β} (a : Blind p) (b : ∀ x, Blind (f x)) : Blind (p >>= f) := fun y _ _ _ h =>
  let ⟨_, _, u, v⟩ := bind_inv h; ⟨(b _ y _ _ _ v).1.trans (a y _ _ _ u).1, (bind_eq (a y _ _ _ u).2).trans (b _ y _ _ _ v).2⟩
theorem set_at {k} (h : k ≠ 10) (s : List Str) (y) : (s.set 10 y).getD k [] = s.getD k [] := by simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h.symm]
theorem Blind.get {k} (h : k ≠ 10) (n) : Blind (get k n) := fun y s a s' e => by
  rw [ByteValidator.get] at e ⊢
  split_ifs at e with l
  cases e
  exact ⟨List.length_set, by rw [set_at h, if_pos l, List.set_comm _ _ h]⟩
theorem Blind.num {k} (h : k ≠ 10) (n) : Blind (num k n) := bind (get h n) fun _ => pure _
theorem Blind.ite {c : Prop} [Decidable c] {p q : Rd α} (a : Blind p) (b : Blind q) : Blind (if c then p else q) := by split <;> assumption
theorem Blind.leb {k} (h : k ≠ 10) : ∀ f, Blind (leb k f)
  | 0 => nofun
  | f + 1 => bind (num h _) fun _ => ite (pure _) (bind (leb h f) fun _ => pure _)
theorem Blind.many {p : Rd α} (h : Blind p) : ∀ n, Blind (many p n)
  | 0 => pure _
  | n + 1 => bind h fun _ => bind (many h n) fun _ => pure _
theorem Blind.mapM {f : α → Rd β} (h : ∀ a, Blind (f a)) : ∀ l : List α, Blind (l.mapM f)
  | [] => pure _
  | a :: l => List.mapM_cons (f := f) ▸ bind (h a) fun _ => bind (mapM h l) fun _ => pure _
theorem blinds (t f) : Blind (form c t) ∧ Blind (mints t) ∧ Blind (ext c f) ∧ Blind (f.clear c) := by
  unfold form mints ext Form.clear
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  repeat' first | exact .pure _ | exact .num (by decide) _ | exact .leb (by decide) _ | exact .get (by decide) _ | refine .many ?_ _ | refine .mapM (fun _ => ?_) _ | refine .ite ?_ ?_ | refine .bind ?_ fun _ => ?_
theorem forms_swap {t y} : ∀ {n n' s l s'}, forms c t n s = some (l, s') → l.length < n → l.length ≤ n' → s'.length = s.length ∧ forms c t n' (s.set 10 y) = some (l, s'.set 10 y)
  | n + 1, n', s, _, _, h, a, b => by
    rw [forms] at h
    beta_reduce at h
    split_ifs at h with e
    · cases h; exact ⟨rfl, forms_nil _ _ _ ((set_at (by decide) _ _).trans e)⟩
    · obtain ⟨f, _, u, h⟩ := bind_inv h; obtain ⟨l, _, v, ⟨⟩⟩ := bind_inv h
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt b)
      have x := (blinds (c := c) t f).1
      obtain ⟨w, z⟩ := forms_swap (y := y) v (Nat.lt_of_succ_lt_succ a) (Nat.le_of_succ_le_succ b)
      exact ⟨w.trans (x y _ _ _ u).1, (if_neg (by rwa [set_at (by decide)])).trans ((bind_eq (x y _ _ _ u).2).trans (bind_eq z))⟩
theorem many_len {p : Rd α} : ∀ {n s l s'}, many p n s = some (l, s') → l.length = n
  | 0, _, _, _, h => by cases h; rfl
  | _ + 1, _, _, _, h => by obtain ⟨_, _, -, h⟩ := bind_inv h; obtain ⟨_, _, v, ⟨⟩⟩ := bind_inv h; exact congrArg (· + 1) (many_len v)
theorem cut_len : ∀ ns (l : List α), (cut ns l).length = ns.length
  | [], _ => rfl
  | _ :: ns, _ => congrArg (· + 1) (cut_len ns _)
theorem many_col : ∀ (sl : List Str) {s : List Str}, 10 < s.length → (∀ x ∈ sl, x.length < 2 ^ 28) → many (leb 10 5 >>= get 10) sl.length (s.set 10 (body sl)) = some (sl, s.set 10 [])
  | [], _, _, _ => rfl
  | x :: sl, s, l, h => by
    have := h x (.head _)
    rw [List.length_cons, many, bind_eq ((bind_eq (leb_app (x := x.length) (x ++ body sl) 4 (by simp [l, body]) (by omega))).trans (get_app x (body sl) (by simp [l]) rfl)),
      List.set_set, List.set_set]
    exact bind_eq (many_col sl l fun y m => h y (.tail _ m))
def Only (p : Rd α) : Prop := ∀ s a s', p s = some (a, s') → s'.set 10 [] = s.set 10 []
theorem Only.bind {p : Rd α} {f : α → Rd β} (a : Only p) (b : ∀ x, Only (f x)) : Only (p >>= f) := fun _ _ _ h => let ⟨_, _, u, v⟩ := bind_inv h; (b _ _ _ _ v).trans (a _ _ _ u)
theorem Only.pure (a : α) : Only (pure a) := by rintro _ _ _ ⟨⟩; rfl
theorem Only.get (n) : Only (get 10 n) := fun _ _ _ e => by rw [ByteValidator.get] at e; split_ifs at e; cases e; exact List.set_set ..
theorem Only.leb : ∀ f, Only (leb 10 f)
  | 0 => nofun
  | f + 1 => bind (bind (get _) fun _ => pure _) fun _ => by split; exacts [pure _, bind (leb f) fun _ => pure _]
theorem Only.many {p : Rd α} (h : Only p) : ∀ n, Only (many p n)
  | 0 => pure _
  | n + 1 => bind h fun _ => bind (many h n) fun _ => pure _
variable {sl : List Str} (u : ∀ x ∈ sl, x.length < 2 ^ 28)
include u in
theorem rlog_swap {s w s'} (h : rlog s = some (w, s')) (n : sl.length = w.length) (l : 10 < s.length) : rlog (s.set 10 (body sl)) = some ((w.map (·.1)).zip sl, s'.set 10 []) := by
  obtain ⟨ns, _, a1, h⟩ := bind_inv h; obtain ⟨_, _, a2, h⟩ := bind_inv h; obtain ⟨_, _, a3, h⟩ := bind_inv h; obtain ⟨od, _, a4, h⟩ := bind_inv h
  obtain ⟨_, _, a5, h⟩ := bind_inv h; obtain ⟨cs, t, a6, h⟩ := bind_inv h; obtain ⟨s0, _, a7, h⟩ := bind_inv h
  split at h <;> rename_i e <;> cases h
  have l6 := many_len a6; have l7 := many_len a7
  rw [List.length_zip, cut_len, l6, l7, min_self] at n
  rw [List.map_fst_zip (by rw [cut_len]; omega), Only.many (.bind (.leb _) .get) _ _ _ _ a7]
  subst n
  have o : 9 ≠ 10 := by decide
  obtain ⟨c1, a1⟩ := Blind.leb o _ (body sl) _ _ _ a1; obtain ⟨c2, a2⟩ := Blind.get o _ (body sl) _ _ _ a2; obtain ⟨c3, a3⟩ := Blind.leb o _ (body sl) _ _ _ a3
  obtain ⟨c4, a4⟩ := (Blind.num o _).many _ (body sl) _ _ _ a4; obtain ⟨c5, a5⟩ := Blind.get o _ (body sl) _ _ _ a5
  obtain ⟨c6, a6⟩ := ((Blind.leb o _).bind fun _ => (Blind.get o _).bind fun _ => .pure _).many _ (body sl) _ _ _ a6
  refine (bind_eq a1).trans ((bind_eq a2).trans ((bind_eq a3).trans ((bind_eq a4).trans ((bind_eq a5).trans ((bind_eq a6).trans ((bind_eq (many_col sl (by omega) u)).trans ?_))))))
  rw [if_pos ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, by simp [l, body], (set_at (by decide) _ _).trans e.2.2.2.2.2⟩]; rfl
theorem rlog_nil {s} (e : s.getD 10 [] = []) : ((rlog s).map (·.1)).getD [] = [] := by
  cases h : rlog s with
  | none => rfl
  | some w =>
    iterate 6 obtain ⟨_, _, -, h⟩ := bind_inv h
    obtain ⟨_ | _, _, -, h⟩ := bind_inv h <;> split at h <;> rename_i x <;> cases h
    · exact List.zip_nil_right
    · have := x.2.2.2.2.1
      rw [e, List.flatMap_cons, lebE] at this
      split at this <;> cases this
theorem flat_zip {ix : List (List α)} (n : sl.length = ix.length) : (ix.zip sl).flatMap (·.1) = ix.flatten := by rw [List.flatMap_def, List.map_fst_zip n.ge]
variable {net : Net} {g : Log} {v : LS} {b : Str} {k : Blk}
/-- What owed tests of the bytes, enough to reseal b with sl: one seal per list of k, fewer than 256 seals of at most 172000 bytes each. -/
def Room (b : Str) (k : Blk) (sl : List Str) : Prop := (sl.length = k.lists.length ∧ (∀ x ∈ k.cols.set 10 [], x.length < 2 ^ 28) ∧ k.ys.length < b.length ∧ k.ys.length ≤ (k.cols.getD 1 []).length) ∧
  sl.length < 256 ∧ ∀ x ∈ sl, x.length ≤ 172000
def SealReads.re (k : Blk) (sl : List Str) : Blk := {k with cols := k.cols.set 10 (body sl), lists := (k.lists.map (·.1)).zip sl}
theorem bytes (h : cols b = some k.cols) (R : Room b k sl) : let b' := reseal b sl; let cs := (SealReads.re k sl).cols; (k.cols.length = 12 ∧ cols b' = some cs ∧ k.ys.length ≤ b'.length) ∧
    (∀ o n, o + n ≤ 164 → sub b' o n = sub b o n) ∧ b'.drop 196 = body cs ∧ (∀ x ∈ cs, x.length < 2 ^ 28) ∧ hc 12 (cs.zipIdx.flatMap fun z => hc z.2 z.1) = sub b' 164 32 ∧
    b'.length ≤ 244 + ((k.cols.set 10 []).map List.length).sum + sl.length * 172004 := by
  intro b' cs
  obtain ⟨⟨_, _⟩, a, e⟩ := Option.map_eq_some_iff.1 h
  have n : k.cols.length = 12 := e ▸ many_len a
  have l : (b.take 164).length = 164 := List.length_take_of_le (not_lt.1 fun x => by rw [List.drop_of_length_le (by omega)] at a; cases a)
  have y := (body_len sl fun x m => (R.2.2 x m).trans_lt (by decide)).trans (add_le_add_right (List.sum_le_card_nsmul _ _ (List.forall_mem_map.2 R.2.2)) _)
  rw [List.length_map, smul_eq_mul] at y
  have z : ∀ x ∈ cs, x.length < 2 ^ 28 := fun x m => (List.mem_or_eq_of_mem_set (show x ∈ (k.cols.set 10 []).set 10 (body sl) by rwa [List.set_set])).elim (R.1.2.1 x) fun e => by have := R.2.1; rw [e]; omega
  have eb : b' = b.take 164 ++ (hc 12 (cs.zipIdx.flatMap fun z => hc z.2 z.1) ++ body cs) := by simp only [b', reseal, h]; rfl
  have d1 : b'.drop 164 = _ := eb ▸ List.drop_left' l
  have d2 : b'.drop (164 + 32) = _ := List.drop_drop.symm.trans ((congrArg _ d1).trans (List.drop_left' (hc_len _ _)))
  have w := body_len cs z
  have n' : cs.length = 12 := List.length_set.trans n
  refine ⟨⟨n, by rw [cols, d2, ← n', StateT.run', many_body cs z]; rfl, R.1.2.2.2.trans ?_⟩, fun o m x => ?_, d2, z, by rw [sub, d1, List.take_left' (hc_len _ _)], ?_⟩
  · rw [← set_at (by decide) _ (body sl), List.getD_eq_getElem _ _ (by rw [List.length_set]; omega)]
    exact ((List.sublist_append_right _ _).trans ((List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun x => lebE 5 x.length ++ x) (List.getElem_mem _))).trans (show (body cs).Sublist b' from d2 ▸ List.drop_sublist _ _))).length_le
  · rw [sub, sub, eb, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), List.drop_take, List.take_take, min_eq_left (by omega)]
  · rw [eb]
    simp only [cs, SealReads.re, List.length_append, l, hc_len, List.map_set, List.sum_set, List.length_map, List.length_set, n, Nat.reduceLT, if_true, List.length_nil] at w ⊢
    omega
theorem swap {u : (List Mint × List Form) × List Str} {x : List Ext × List Str} {w : List (List ℕ × Str) × List Str} {l t} (R : Room b k sl) (h1 : cols b = some k.cols)
    (h2 : rdBlk c t b.length k.cols = some u) (h3 : (u.1.2.mapM (ext c) : Rd _) u.2 = some x) (n : k.ys.map (·.f) = u.1.2) (h4 : (if k.ys.isEmpty then some ([], x.2) else rlog x.2) = some w)
    (h5 : ∀ y ∈ w.2.take 11, y = []) (h6 : cover (k.ys.flatMap (·.st)).toArray w.1 = some k.lists) (h7 : (moves c b t).run' k.cols = some l) (h8 : l.1.map (·.1) = u.1.2) :
    let b' := reseal b sl; let k' := SealReads.re k sl; ∃ r0 r1 w', rdBlk c t b'.length k'.cols = some (u.1, r0) ∧ (u.1.2.mapM (ext c) : Rd _) r0 = some (x.1, r1) ∧
      (if k.ys.isEmpty then some ([], r1) else rlog r1) = some w' ∧ (∀ y ∈ w'.2.take 11, y = []) ∧ cover (k.ys.flatMap (·.st)).toArray w'.1 = some k'.lists ∧ (moves c b' t).run' k'.cols = some l := by
  obtain ⟨⟨n12, -, fu⟩, hd, -⟩ := bytes h1 R
  have f0 := R.1.2.2.1
  rw [← List.length_map (·.f), n] at fu f0
  obtain ⟨_, _, a1, h2⟩ := bind_inv h2; obtain ⟨fs, _, a2, ⟨⟩⟩ := bind_inv h2
  obtain ⟨c1, a1⟩ := (blinds (c := c) t ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, [], [], [], []⟩).2.1 (body sl) _ _ _ a1
  obtain ⟨c2, a2⟩ := forms_swap (y := body sl) a2 f0 fu
  obtain ⟨c3, a3⟩ := (Blind.mapM (fun f => (blinds t f).2.2.1) _) (body sl) _ _ _ h3
  obtain ⟨S, a4, h6⟩ := Option.bind_eq_some_iff.1 h6
  obtain ⟨_, a5, e⟩ := Option.bind_eq_some_iff.1 h6
  have e := Option.some.inj e
  have nw : sl.length = w.1.length := by rw [R.1.1, ← e, List.length_map]
  refine ⟨_, _, ((w.1.map (·.1)).zip sl, w.2.set 10 []), (bind_eq a1).trans (bind_eq a2), a3, ?_, fun y m => (List.mem_or_eq_of_mem_set (List.take_set ▸ m)).elim (h5 y) id, ?_, ?_⟩
  · split_ifs at h4 ⊢
    · cases h4; rw [List.eq_nil_of_length_eq_zero nw]; rfl
    · exact rlog_swap (fun x m => (R.2.2 x m).trans_lt (by decide)) h4 nw (by dsimp only at c3; omega)
  · rw [cover, flat_zip (by simpa using nw), ← List.flatMap_def, a4]
    refine Option.bind_eq_some_iff.2 ⟨_, rfl, Option.bind_eq_some_iff.2 ⟨_, a5, congrArg some ?_⟩⟩
    simp only [SealReads.re, ← e, List.map_map, List.zip_map_left]; rfl
  · obtain ⟨⟨_, _⟩, h7', rfl⟩ := Option.map_eq_some_iff.1 h7
    obtain ⟨_, _, b1, h⟩ := bind_inv h7'; obtain ⟨f, _, b2, h⟩ := bind_inv h; obtain ⟨_, _, b3, ⟨⟩⟩ := bind_inv h
    obtain rfl : f = fs := (List.map_fst_zip (by rw [List.length_map, len_map b3])).symm.trans h8
    rw [StateT.run', moves, show (reseal b sl).take 4 = b.take 4 from hd 0 4 (by decide)]
    erw [bind_eq (((Blind.leb (by decide) _).bind (Blind.get (by decide) _).many) _ _ _ _ b1).2, bind_eq (forms_swap b2 f0 fu).2,
      bind_eq ((Blind.mapM (fun f => (blinds t f).2.2.2) _) _ _ _ _ b3).2]; rfl
theorem lax_swap (h : v.lax c net g b = some k) (R : Room b k sl) : cols b = some k.cols ∧ v.lax c net g (reseal b sl) = some (SealReads.re k sl) ∧
    (∀ ch : Chain, ch.len = v.len → ch.add c (reseal b sl) = ch.add c b) ∧ ∀ v', v.step c net g b = some (v', k) → v.step c net g (reseal b sl) = some (v', SealReads.re k sl) := by
  have B := @Option.bind_eq_some_iff
  obtain ⟨cs, h1, h⟩ := B.1 h; obtain ⟨u, h2, h⟩ := B.1 h; obtain ⟨x, h3, h⟩ := B.1 h; obtain ⟨ys, hz, h⟩ := B.1 h; obtain ⟨w, h4, h⟩ := B.1 h
  obtain ⟨_, h5, h⟩ := B.1 h; obtain ⟨ls, h6, h⟩ := B.1 h; obtain ⟨l, h7, h⟩ := B.1 h; obtain ⟨_, h8, ⟨⟩⟩ := B.1 h
  obtain ⟨r0, r1, w', a2, a3, a4, a5, a6, a7⟩ := swap R h1 h2 h3 (mines_f hz) h4 (test_eq.1 h5) h6 h7 (test_eq.1 h8)
  have a1 := (bytes h1 R).1.2.1
  have a5 : test _ = some () := test_eq.2 a5
  refine ⟨h1, B.2 ⟨_, a1, B.2 ⟨_, a2, B.2 ⟨_, a3, B.2 ⟨_, hz, B.2 ⟨_, a4, B.2 ⟨_, a5, B.2 ⟨_, a6, B.2 ⟨_, a7, B.2 ⟨_, h8, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩,
    fun ch e => (add_of a1 a2 a7 ch e).trans (add_of h1 h2 h7 ch e).symm, fun v' s => ?_⟩
  simp only [LS.step, bind, h1, h2, h3, hz, h4, h5, h6, h7, a1, a2, a3, a4, a5, a6, a7, Option.bind_some] at s ⊢
  simp only [SealReads.re, part, set_at (show 0 ≠ 10 by decide), set_at (show 11 ≠ 10 by decide)] at s ⊢
  obtain ⟨_, s1, s⟩ := B.1 s; obtain ⟨_, s2, s⟩ := B.1 s; obtain ⟨_, s3, s⟩ := B.1 s; obtain ⟨_, s4, s⟩ := B.1 s; obtain ⟨_, s5, s⟩ := B.1 s
  obtain ⟨_, s6, s⟩ := B.1 s; obtain ⟨_, s7, ⟨⟩⟩ := B.1 s
  exact B.2 ⟨_, s1, B.2 ⟨_, s2, B.2 ⟨_, s3, B.2 ⟨_, s4, B.2 ⟨_, s5, B.2 ⟨_, s6, B.2 ⟨_, s7, rfl⟩⟩⟩⟩⟩⟩⟩
theorem re_log (cb : cols b = some k.cols) (R : Room b k sl) (n : sl.length = (ixOf k.cols).length) : ((rlog (SealReads.re k sl).cols).map (·.1)).getD [] = (ixOf k.cols).zip sl := by
  rw [ixOf] at n ⊢
  cases q : rlog k.cols with
  | some w => rw [q, List.length_map] at n; exact congrArg (Option.getD · []) (congrArg _ (rlog_swap (fun x m => (R.2.2 x m).trans_lt (by decide)) q n ((bytes cb R).1.1 ▸ by decide)))
  | none => rw [q] at n; exact rlog_nil (by simp [SealReads.re, List.eq_nil_of_length_eq_zero n, body, (bytes cb R).1.1])
structure Too (x y : Except String α) : Prop where
  ok : ∀ a, x = .ok a → ∃ a, y = .ok a
theorem Too.bind {x : Except String α} {f f' : α → Except String β} (h : ∀ a, Too (f a) (f' a)) : Too (x >>= f) (x >>= f') :=
  ⟨fun _ e => let ⟨a, u, w⟩ := bind_ok.1 e; ((h a).1 _ w).imp fun _ z => bind_ok.2 ⟨a, u, z⟩⟩
theorem Too.skip {x : Except String Unit} {p e} {f f' : Unit → Except String β} (a : p = true) (h : Too (f ()) (f' ())) : Too (x >>= f) (need p e >>= f') :=
  ⟨fun _ e => let ⟨_, _, w⟩ := bind_ok.1 e; (h.1 _ w).imp fun _ z => bind_ok.2 ⟨(), if_pos a, z⟩⟩
theorem more_swap {ru v' m} (h : cols b = some k.cols) (R : Room b k sl) (z : 244 + ((k.cols.set 10 []).map List.length).sum + sl.length * 172004 ≤ ru.r[9]!) :
    Too (more c net ru g v v' m b k) (more c net ru g v v' m (reseal b sl) (SealReads.re k sl)) := by
  obtain ⟨-, hd, a1, a2, a3, a4⟩ := bytes h R
  obtain ⟨L, e, e'⟩ : ∃ L : List ((List Stmt × Str) × Str), k.lists = L.map (·.1) ∧ (SealReads.re k sl).lists = L.map fun z => (z.1.1, z.2) :=
    ⟨k.lists.zip sl, (List.map_fst_zip R.1.1.ge).symm, List.zip_map_left⟩
  unfold more
  refine .skip (decide_eq_true ((a4.trans z).trans (Nat.le_add_right ..))) ?_
  rw [show (reseal b sl).take 4 = b.take 4 from hd 0 4 (by decide), hd 4 32 (by decide), hd 36 64 (by decide), hd 100 32 (by decide), hd 132 32 (by decide), e, e']
  refine .bind fun _ => .skip (decide_eq_true ⟨a1, List.all_eq_true.2 fun x m => decide_eq_true (a2 x m)⟩) (.skip (decide_eq_true a3) ?_)
  simp only [SealReads.re, set_at (show 0 ≠ 10 by decide), set_at (show 1 ≠ 10 by decide), List.length_map, List.forIn_map]
  cases v'.anc.head? <;> cases v'.files[min (c.ix (v.len + 1)) 1023]? <;> dsimp only <;>
  repeat' first | exact ⟨fun _ _ => ⟨_, rfl⟩⟩ | refine .bind fun _ => ?_ | exact ⟨fun _ e => ⟨_, e⟩⟩ | split
end ByteValidator.LaxLedger
