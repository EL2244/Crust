import UnprovedHeights.Proofs.BlankBlocks
/-! What V takes, other takes, into the same state. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.TakenAlike
open ExecLedger LedgerBytes LaxLedger
attribute [local irreducible] H hc tq grow shut zid
variable {α : Type} {c : Cfg} {net : Net} {g : Log} {v v' : LS} {b b' : Str} {k : Blk} {u' : List Str}
structure Use (n : ℕ) (p : Rd α) : Prop where
  ok : ∀ s a t, p s = some (a, t) → (at' s 8).length = n + (at' t 8).length
theorem Use.bind {β n} {p : Rd β} {f : β → Rd α} (a : Prs (· ≠ 8) p) (b : ∀ x, Use n (f x)) : Use n (p >>= f) :=
  ⟨fun _ _ _ h => let ⟨_, _, u, w⟩ := bind_inv h; ((a.all u).1 8).2 (· rfl) ▸ (b _).1 _ _ _ w⟩
theorem Use.last {n} {e : Str → α} : Use n (get 8 n >>= fun x => pure (e x)) := ⟨fun _ _ _ h => by
  obtain ⟨_, _, u, ⟨⟩⟩ := bind_inv h
  obtain ⟨rfl, l, w⟩ := get_inv u
  rw [w, if_pos rfl, List.length_drop]; rw [List.length_take] at l; omega⟩
theorem use_all : ∀ l : List Form, Use (l.map (·.stubs c)).sum (l.mapM (ext c))
  | [] => ⟨fun _ _ _ h => by cases h; exact (Nat.zero_add _).symm⟩
  | f :: l => ⟨fun _ _ _ h => by
    rw [List.mapM_cons] at h
    obtain ⟨_, _, a, h⟩ := bind_inv h; obtain ⟨_, _, d, ⟨⟩⟩ := bind_inv h
    have s : Use (f.stubs c) (ext c f) := by
      unfold ext
      refine iteInduction (fun _ => .bind (.pure _) fun _ => ?_) fun _ => .bind (by prs) fun _ => .bind (by prs) fun _ => .bind (by prs) fun _ => .bind (by prs) fun _ =>
        .bind (by prs) fun _ => .bind (by prs) fun _ => .bind (by prs) fun _ => .bind (.pure _) fun _ => ?_ <;> exact .bind (by prs) fun _ => .last
    rw [s.1 _ _ _ a, (use_all l).1 _ _ _ d, List.map_cons, List.sum_cons, Nat.add_assoc]⟩
theorem rlog_one {C} (h : 0 < C ∧ C ≤ 65536) : rlog [[], [], [], [], [], [], [], [], [], [1, 0, 0, 0, 0] ++ (lebE 5 C ++ lebE 5 C), [0], []] =
    some ([(List.range C, [])], [[], [], [], [], [], [], [], [], [], [], [], []]) := by
  refine Leb 1 _ rfl (by decide) <| Get [0, 0] _ rfl rfl <| Leb 0 _ rfl (by decide) ?_
  simp only [many, bind_assoc, pure_bind]
  refine Get [0] _ rfl rfl <| Leb C _ rfl (by omega) <| Get (lebE 5 C) _ (nil _) (if_neg h.1.ne').symm <| Leb 0 [] rfl (by decide) <| Get [] _ rfl rfl ?_
  rw [List.sum_singleton, min_eq_left (by omega), if_pos ⟨by decide, by simp; omega, .inl trivial, by omega, rfl, congrArg ([1, 0, 0, 0, 0] ++ ·) (nil _)⟩, if_pos trivial, cut,
    List.take_of_length_le (by simp)]; rfl
theorem mines_n : ∀ {fs xs ys}, mines c net g v fs xs = some ys → ∀ y ∈ ys, y.st.length = (y.f.n + 1) / 2 ∧ y.f.t = v.len
  | [], _, _, h => by cases h; nofun
  | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, _, h => by
    obtain ⟨_, p, q⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, o, rfl⟩ := Option.map_eq_some_iff.1 q
    refine List.forall_mem_cons.2 ⟨?_, mines_n o⟩
    obtain ⟨_, t, p⟩ := Option.bind_eq_some_iff.1 p
    iterate 7 obtain ⟨_, -, p⟩ := Option.bind_eq_some_iff.1 p
    cases p; exact ⟨by simp, (test_eq.1 t).2.1⟩
/-- The forms as blank reads them; the length of column 8; if the form sizes sum to at most 65536, a block with the same first 164 bytes whose columns 9 and 10 hold the one-run log (empty if there are no forms), agreeing elsewhere, steps to the same state. -/
theorem step_log (h : v.step c net g b = some (v', k)) : let l := k.ys.map (·.f); let n := (l.map fun f => (f.n + 1) / 2).sum
    ((∀ e, E Off k.cols e → (forms c v.len (at' e 1).length).run' e = some l) ∧ (at' k.cols 8).length = (l.map (·.stubs c)).sum) ∧
    ((l.map (·.n)).sum ≤ 65536 → cols b' = some u' → b'.take 164 = b.take 164 → E (fun j => j < 9 ∨ 10 < j) k.cols u' →
    at' u' 9 = (if l = [] then [] else [1, 0, 0, 0, 0] ++ (lebE 5 n ++ lebE 5 n)) → at' u' 10 = (if l = [] then [] else [0]) →
    ∃ ls, v.step c net g b' = some (v', {k with cols := u', lists := ls})) := by
  have B := @Option.bind_eq_some_iff
  obtain ⟨cs, h1, h⟩ := B.1 h; obtain ⟨u, h2, h⟩ := B.1 h; obtain ⟨x, h3, h⟩ := B.1 h; obtain ⟨_, s1, h⟩ := B.1 h; obtain ⟨_, s2, h⟩ := B.1 h; obtain ⟨ys, hz, h⟩ := B.1 h
  obtain ⟨_, s3, h⟩ := B.1 h; obtain ⟨_, s4, h⟩ := B.1 h; obtain ⟨_, s5, h⟩ := B.1 h; obtain ⟨w, h4, h⟩ := B.1 h; obtain ⟨_, h5, h⟩ := B.1 h; obtain ⟨ls, -, h⟩ := B.1 h
  obtain ⟨l, h7, h⟩ := B.1 h; obtain ⟨_, s6, h⟩ := B.1 h; obtain ⟨_, s7, ⟨⟩⟩ := B.1 h
  have z : ∀ j < 9, at' x.2 j = [] := fun j o => by
    have z := nil_iff.1 (test_eq.1 h5) j (by omega)
    split_ifs at h4
    · cases h4; exact z
    · obtain ⟨_, p, q⟩ := (rlog_loc h4 rfl rfl).2
      obtain rfl : w.2 = _ := congrArg Prod.snd (Option.some.inj (h4.symm.trans p))
      exact (if_neg (by omega)).symm.trans ((q j).symm.trans z)
  have f := mines_f hz
  dsimp only
  rw [f]
  refine ⟨⟨fun e r => ?_, ?_⟩, fun n a1 hd r c9 c10 => ?_⟩
  · obtain ⟨_, _, p, q0⟩ := bind_inv h2; obtain ⟨_, _, q, ⟨⟩⟩ := bind_inv q0
    have m := (Prs.all (A := (· = 0)) (by unfold mints; prs) p).1
    have := forms_len q; have := (m 1).1; have := col_ok h1
    exact congrArg (Option.map Prod.fst) (forms_e (fun _ => id) q (by omega) (by rw [r 1 (.inl (by decide))]; omega)
      fun j o => (r j (.inl (by omega))).trans ((m j).2 (by omega)).symm).choose_spec.1
  · obtain ⟨_, p, -, q⟩ := rd_e (A := fun _ => True) (fun _ _ => trivial) h1 h1 (fun _ _ => rfl) h2
    obtain rfl : u.2 = _ := congrArg Prod.snd (Option.some.inj (h2.symm.trans p))
    rw [← q 8 (by decide), (use_all _).1 _ _ _ h3, z 8 (by decide)]; rfl
  obtain ⟨r0, a2, r2, q2⟩ := rd_e (fun _ _ => .inl (by omega)) h1 a1 r h2
  have P := (Prs.mapM (fun f => (prs (c := c) 0 f).2.2.mono (B := fun j => j < 9 ∨ 10 < j) (by omega)) u.1.2)
  obtain ⟨r1, a3, r3⟩ := (P.all h3).2 _ r2
  have y := fun j (o : j = 9 ∨ j = 10) => (((P.all a3).1 j).2 (by omega)).trans (q2 j (by omega))
  have ln : (ys.flatMap (·.st)).length = (u.1.2.map fun f => (f.n + 1) / 2).sum ∧ (ys.flatMap (·.st)).length ≤ (u.1.2.map (·.n)).sum ∧ ys.length ≤ (ys.flatMap (·.st)).length := by
    have t := fun y m => (mines_st hz y m).1
    have o := fun y m => (mines_n hz y m).1
    rw [← f, List.length_flatMap, List.map_map, List.map_map]
    exact ⟨congrArg _ (List.map_congr_left o), List.sum_le_sum fun y m => by rw [o y m]; dsimp; omega,
      (List.length_map _).symm.trans_le (List.length_le_sum_of_one_le _ (List.forall_mem_map.2 fun y m => List.length_pos_iff.2 (t y m).1.2))⟩
  obtain ⟨w', ls', a4, a5, a6⟩ : ∃ w' ls', (if ys.isEmpty then some ([], r1) else rlog r1) = some w' ∧ test (∀ y ∈ w'.2.take 11, y = []) = some () ∧
      cover (ys.flatMap (·.st)).toArray w'.1 = some ls' := by
    rcases ys with _ | ⟨y0, ys⟩
    · rw [if_pos (show u.1.2 = [] from f.symm)] at c9 c10
      refine ⟨_, [], rfl, test_eq.2 (nil_iff.2 fun j o => ?_), by simp [cover, test]⟩
      obtain o | rfl | rfl : j < 9 ∨ j = 9 ∨ j = 10 := by omega
      exacts [(r3 j (.inl o)).trans (z j o), (y _ (.inl rfl)).trans c9, (y _ (.inr rfl)).trans c10]
    · rw [if_neg (f ▸ nofun)] at c9 c10
      obtain ⟨_, p, q⟩ := (rlog_loc (s' := r1) (rlog_one (C := ((y0 :: ys).flatMap (·.st)).length) (by rw [List.length_cons] at ln; omega))
        ((y _ (.inl rfl)).trans (ln.1 ▸ c9)) ((y _ (.inr rfl)).trans c10)).2
      refine ⟨_, _, p, test_eq.2 (nil_iff.2 fun j o => (q j).trans ?_), cover_all ..⟩
      obtain o | rfl | rfl : j < 9 ∨ j = 9 ∨ j = 10 := by omega
      exacts [(if_neg (by omega)).trans ((r3 j (.inl o)).trans (z j o)), rfl, rfl]
  rw [part, ← show u'.getD 11 [] = cs.getD 11 [] from r 11 (by decide)] at s7
  exact ⟨_, B.2 ⟨_, a1, B.2 ⟨_, a2, B.2 ⟨_, a3, B.2 ⟨_, s1, B.2 ⟨_, s2, B.2 ⟨_, hz, B.2 ⟨_, s3, B.2 ⟨_, s4, B.2 ⟨_, s5, B.2 ⟨_, a4, B.2 ⟨_, a5, B.2 ⟨_, a6,
    B.2 ⟨_, moves_e (fun _ _ => .inl (by omega)) h1 a1 r hd h7, B.2 ⟨_, s6, B.2 ⟨_, s7, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
structure Sm (z : Str) (x y : Except String MS) : Prop where
  ok : ∀ a, x = .ok a → y = .ok {a with hh := z}
theorem Sm.bind {z} {x : Except String α} {f f'} (h : ∀ a, Sm z (f a) (f' a)) : Sm z (x >>= f) (x >>= f') :=
  ⟨fun _ e => let ⟨a, u, w⟩ := bind_ok.1 e; bind_ok.2 ⟨a, u, (h a).1 _ w⟩⟩
theorem for_le {σ : Type} {f : α → ℕ × σ → Except String (ForInStep (ℕ × σ))} (h : ∀ a s, Ends (fun r => ∃ s', r = .yield s' ∧ s.1 ≤ s'.1) (f a s)) {l : List α} {s r}
    (e : forIn l s f = .ok r) : s.1 ≤ r.1 :=
  (ClearSideFacts.for_all (s.1 ≤ ·.1) (fun _ => True) _ _ (fun a _ z i r e => (h a z r e).imp fun _ => .imp_right fun j => ⟨i.trans j, trivial⟩) le_rfl _ e).1
theorem more_bare {ru m m'} (x : cols b = some k.cols) (h : more c net ru g v v' m b k = .ok m') : let e := put3 k.cols [] [] []
    (∀ x ∈ k.cols, x.length < 2 ^ 28) ∧ more c net ru g v v' m (refit b e) {k with cols := e, lists := []} = .ok {m' with hh := hc 13 ((c.br v.len).bd ++ (refit b e).take 196)} := by
  intro e
  obtain ⟨-, n, l⟩ := col_ok x
  unfold more at h ⊢
  obtain ⟨_, a0, h⟩ := bind_ok.1 h; obtain ⟨_, a1, h⟩ := bind_ok.1 h; obtain ⟨_, a2, h⟩ := bind_ok.1 h; obtain ⟨_, -, h⟩ := bind_ok.1 h
  obtain ⟨a2, a3⟩ := of_decide_eq_true (need_ok a2)
  have z : ∀ x ∈ k.cols, x.length < 2 ^ 28 := fun x m => of_decide_eq_true (List.all_eq_true.1 a3 x m)
  have l4 : (b.take 164).length = 164 := List.length_take_of_le (by omega)
  have d0 : (refit b e).take 164 = _ := List.take_left' l4
  have d1 : (refit b e).drop 164 = _ := List.drop_left' l4
  have d2 : (refit b e).drop (164 + 32) = _ := List.drop_drop.symm.trans ((congrArg _ d1).trans (List.drop_left' (hc_len _ _)))
  have hd : ∀ o n, o + n ≤ 164 → sub (refit b e) o n = sub b o n := fun o n x => by
    simpa only [sub, List.drop_take, List.take_take, min_eq_left (show n ≤ 164 - o by omega)] using congrArg (sub · o n) d0
  have s : ∀ (u : List Str) i, (body (u.set i [])).length ≤ (body u).length ∧ ((∀ x ∈ u, x.length < 2 ^ 28) → ∀ x ∈ u.set i [], x.length < 2 ^ 28) := fun u i =>
    ⟨by induction u generalizing i with
      | nil => rfl
      | cons y u ih =>
        have : 1 ≤ (lebE 5 y.length).length := by rw [lebE]; split <;> simp
        cases i <;> simp only [body, List.set, List.flatMap_cons, List.length_append] at ih ⊢
        exacts [Nat.add_le_add_right (le_add_right this) _, Nat.add_le_add_left (ih _) _],
    fun o x m => (List.mem_or_eq_of_mem_set m).elim (o x) fun q => q ▸ by decide⟩
  refine ⟨z, bind_ok.2 ⟨(), if_pos (decide_eq_true (le_trans ?_ (of_decide_eq_true (need_ok a0)))), ?_⟩⟩
  · have : (body e).length ≤ (b.drop 196).length := a2 ▸ (s _ _).1.trans ((s _ _).1.trans (s _ _).1)
    show (_ ++ (_ ++ body e)).length ≤ _
    simp only [List.length_append, l4, hc_len, List.length_drop] at this ⊢; omega
  rw [show (refit b e).take 4 = b.take 4 from hd 0 4 (by decide), hd 4 32 (by decide), hd 36 64 (by decide), hd 100 32 (by decide), hd 132 32 (by decide)]
  refine bind_ok.2 ⟨_, a1, bind_ok.2 ⟨(), if_pos (decide_eq_true ⟨d2, List.all_eq_true.2 fun x m => decide_eq_true ((s _ _).2 ((s _ _).2 ((s _ _).2 z)) x m)⟩),
    bind_ok.2 ⟨(), if_pos (decide_eq_true (by rw [sub, d1, List.take_left' (hc_len _ _)])), Sm.ok ?_ _ h⟩⟩⟩
  simp only [show e.getD 0 [] = k.cols.getD 0 [] from (e3 n ..).1 0 (.inl (by decide)), show e.getD 1 [] = k.cols.getD 1 [] from (e3 n ..).1 1 (.inl (by decide))]
  clear h
  iterate 9 refine .bind fun _ => ?_
  split; swap; exact ⟨nofun⟩
  split; swap; exact ⟨nofun⟩
  iterate 3 refine .bind fun _ => ?_
  split; swap; exact ⟨fun _ e => pure_ok.1 e ▸ rfl⟩
  refine ⟨fun a h => ?_⟩
  obtain ⟨_, -, h⟩ := bind_ok.1 h; obtain ⟨r, q, h⟩ := bind_ok.1 h
  replace q := for_le (fun _ s => by
    refine .bind fun _ _ => .bind fun o e => .pure ⟨_, rfl, ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (for_le (r := o) (fun _ z => ?_) e)⟩
    repeat' split
    all_goals exact .pure ⟨_, rfl, by dsimp only; omega⟩) q
  refine bind_ok.2 ⟨(), if_pos (decide_eq_true (Nat.zero_le _)), bind_ok.2 ⟨_, rfl, ?_⟩⟩
  split at h <;> rename_i p <;> [rw [if_pos p]; rw [if_neg p]] <;> obtain ⟨_, -, h⟩ := bind_ok.1 h <;> obtain ⟨_, t, ⟨⟩⟩ := bind_ok.1 h <;> replace t := of_decide_eq_true (need_ok t) <;>
  exact bind_ok.2 ⟨(), if_pos (decide_eq_true (Nat.zero_le _)), bind_ok.2 ⟨(), if_pos (decide_eq_true (by omega)), rfl⟩⟩
end ByteValidator.TakenAlike
