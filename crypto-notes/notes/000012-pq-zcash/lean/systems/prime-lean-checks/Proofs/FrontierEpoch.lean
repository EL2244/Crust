import Proofs.PrunedAgainstFull
/-! The frontier's calls spell the tree; a last anchor fixes its epoch. -/
set_option linter.deprecated false
namespace PrimeDesign.PrunedValidator
variable {c : Cfg} {E : Env} {C : Ev → Prop}
theorem Rp.top : ∀ {n l p}, Rp E C n l p → Rp E A n l p
  | n, _, [], h => by rw [Rp] at h ⊢; exact h
  | _ + 1, _, none :: _, h => ⟨h.1, h.2.top⟩
  | _ + 1, _, some _ :: _, ⟨a, b, e, h1, h2, h⟩ => ⟨a, b, e, h1, ok_true.mpr h2.1, h.top⟩
theorem Rep.top {n l} : ∀ {f}, Rep E C n l f → Rep E A n l f | .inl _, h => Rp.top h | .inr _, h => ⟨h.1, ok_true.mpr h.2.1⟩
theorem push_c {x} : ∀ {n l p f}, Rp E C n l p → Ok E C (push x n p) f → Rep E C n (l ++ [x]) f
  | 0, l, p, _, h, k => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by have := h.lt.1; omega)
    cases ok_pure.mp k; exact ⟨Nat.le_refl _, ok_pure.mpr rfl⟩
  | n + 1, l, p, f, h, k => by
    obtain ⟨g, k1, k2⟩ := ok_bind.mp k
    have key : p.headD none = none → Rp E C n l p.tail → Rep E C (n + 1) (l ++ [x]) f := fun e q => by
      have h2 := push_c q k1
      rw [e] at k2; cases g <;> cases ok_pure.mp k2
      · exact ⟨by simp, h2⟩
      · have := q.lt.1; have := h2.1
        exact ⟨_, [], (List.append_nil _).symm, by simp at *; omega, h2.2, by rw [Rp]⟩
    match p, h with
    | [], h => exact key rfl (by rw [List.tail_nil, Rp]; exact h)
    | none :: p, h => exact key rfl h.2
    | some w :: p, ⟨a, b, e, j1, j2, q⟩ =>
      have h2 := push_c q k1
      rw [e, List.append_assoc]; cases g
      · cases ok_pure.mp k2; exact ⟨a, _, rfl, j1, j2, h2⟩
      · obtain ⟨_, k3, k4⟩ := ok_bind.mp k2
        cases ok_pure.mp k4; exact ⟨by have := h2.1; rw [List.length_append]; omega, node (pos j1) (.inl j1) j2 h2.2 k3⟩
theorem add_c {x l u} : ∀ {f}, Rep E C c.dj l f → Ok E C (add c x f) u → u.1 = x ∧ Rep E C c.dj (l ++ [x]) u.2
  | .inl _, h, k => by obtain ⟨_, a, b⟩ := ok_bind.mp k; cases ok_pure.mp b; exact ⟨rfl, push_c h a⟩
  | .inr _, h, k => by
    cases ok_pure.mp k
    exact ⟨rfl, by have := h.1; rw [List.length_append]; omega, by rw [← sparse_take, List.take_append_of_le_length h.1, sparse_take]; exact h.2⟩
theorem fold_c {e} (he : Ok E C (h .em []) e) : ∀ {n l p r}, Rp E C n l p → Ok E C (p.foldrM (fun o r => h .ys (o.elim [r, e] ([·, r]))) e) r → Ok E C (SparseTrees.sparse .ys n l) r
  | n, _, [], _, k, q => by rw [Rp] at k; subst k; cases ok_pure.mp q; exact SparseTrees.sparse_nil _ _ ▸ he
  | n + 1, l, none :: _, _, k, q => by
    rw [List.foldrM_cons] at q; obtain ⟨_, a, b⟩ := ok_bind.mp q
    exact List.append_nil l ▸ node k.1 (.inr ⟨Nat.le_of_lt k.2.lt.1, rfl⟩) (fold_c he k.2 a) (SparseTrees.sparse_nil _ _ ▸ he) b
  | n + 1, _, some _ :: _, _, ⟨_, _, e, k1, k2, k⟩, q => by
    rw [List.foldrM_cons] at q; obtain ⟨_, a, b⟩ := ok_bind.mp q; exact e ▸ node (pos k1) (.inl k1) k2 (fold_c he k a) b
theorem root_c {n l r} : ∀ {f}, Rep E C n l f → Ok E C (root f) r → Ok E C (SparseTrees.sparse .ys n l) r
  | .inl _, k, q => let ⟨_, a, b⟩ := ok_bind.mp q; fold_c a k b | .inr _, k, q => ok_pure.mp q ▸ k.2
theorem sts_c {y} : ∀ {l : List (W × List W)} {u q v}, Rep E C c.dj q u.2 → Ok E C (l.foldlM (fun t x => do add c (← h .st [t.1, num y, x.1]) t.2) u) v →
    ∃ r, Ok E C (l.foldlM (fun t x => do let a ← h .st [t.1, num y, x.1]; pure (a, t.2 ++ [a])) (u.1, q)) (v.1, r) ∧ Rep E C c.dj r v.2
  | [], _, _, _, k, q => by cases ok_foldlM_nil.mp q; exact ⟨_, ok_pure.mpr rfl, k⟩
  | _ :: _, _, _, _, k, q => by
    obtain ⟨w, a, b⟩ := ok_foldlM_cons.mp q
    obtain ⟨_, a1, a2⟩ := ok_bind.mp a
    obtain ⟨rfl, a3⟩ := add_c k a2
    obtain ⟨r, b1, b2⟩ := sts_c a3 b
    exact ⟨r, ok_foldlM_cons.mpr ⟨_, ok_bind.mpr ⟨_, a1, ok_pure.mpr rfl⟩, b1⟩, b2⟩
theorem tick_c {s : FileHist.St} {f sn ht l p} (k : Rep E C c.dj s.pos f) (h1 : Ok E C (tick c ⟨s.a, s.lo, f, s.words, sn⟩ ht l) p) :
    ∃ z, Ok E C (FileHist.tick c s ht l) z ∧ Rep E C c.dj z.pos p.fr := by
  obtain ⟨u, a1, h1⟩ := ok_bind.mp h1
  obtain ⟨w, a2, h1⟩ := ok_bind.mp h1
  obtain ⟨r, b1, b2⟩ := sts_c (u := (s.a, f)) k a1
  obtain ⟨r', b3, b4⟩ : ∃ r', Ok E C (if l = [] then pure (u.1, r) else do let b ← h .zb [← SparseTrees.sparse .ys c.dj r]; pure (b, r ++ [b])) (w.1, r') ∧ Rep E C c.dj r' w.2 := by
    simp only [ok_ite, ok_bind, ok_pure] at a2 ⊢
    obtain ⟨e, rfl⟩ | ⟨e, _, a2, _, a3, a4⟩ := a2
    · exact ⟨r, .inl ⟨e, rfl⟩, b2⟩
    · obtain ⟨rfl, a5⟩ := add_c b2 a4; exact ⟨_, .inr ⟨e, _, root_c b2 a2, _, a3, rfl⟩, a5⟩
  simp only [ok_ite, ok_bind, ok_pure] at h1
  obtain ⟨e, _, a3, _, a4, _, a5, _, a6, rfl⟩ | ⟨e, rfl⟩ := h1
  · exact ⟨_, ok_bind.mpr ⟨_, b1, ok_bind.mpr ⟨_, b3, ok_ite.mpr (.inl ⟨e, ok_bind.mpr ⟨_, a3, ok_bind.mpr ⟨_, a4, ok_bind.mpr ⟨_, a5, ok_pure.mpr rfl⟩⟩⟩⟩)⟩⟩,
      (add_c (l := []) (f := .inl []) (by rw [Rep, Rp]) a6).2⟩
  · exact ⟨_, ok_bind.mpr ⟨_, b1, ok_bind.mpr ⟨_, b3, ok_ite.mpr (.inr ⟨e, ok_pure.mpr rfl⟩)⟩⟩, b4⟩
theorem q_push {x} : ∀ {n p}, Quiet E (push x n p)
  | 0, _ => .pure | _ + 1, _ => q_push.bind fun _ => by split; exact .pure; exact Quiet.h.bind fun _ => .pure; exact .pure
theorem q_add {x} : ∀ {f}, Quiet E (add c x f) | .inl _ => q_push.bind fun _ => .pure | .inr _ => .pure
theorem q_fold {e : W} : ∀ {p : List (Option W)}, Quiet E (p.foldrM (fun o r => h .ys (o.elim [r, e] ([·, r]))) e)
  | [] => .pure | _ :: _ => by rw [List.foldrM_cons]; exact q_fold.bind fun _ => .h
theorem q_root : ∀ {f}, Quiet E (root f) | .inl _ => Quiet.h.bind fun _ => q_fold | .inr _ => .pure
theorem q_join {a b g ls} : Quiet E (join c a b g ls) := Quiet.h.bind fun _ => Quiet.need.bind fun _ => q_add.bind fun _ => Quiet.foldlM fun _ _ =>
  Quiet.need.bind fun _ => (Quiet.mapM fun _ => (q_name _ _).bind fun _ => .pure).bind fun _ => Quiet.bind ((Quiet.foldlM fun _ _ => Quiet.h.bind fun _ => q_add).bind fun _ =>
    (Quiet.ite .pure (q_root.bind fun _ => Quiet.h.bind fun _ => q_add)).bind fun _ => .ite (((Quiet.mapM fun _ => .h).bind fun _ => SparseTrees.sparse_q _ _).bind fun _ =>
    (Quiet.need.bind fun _ => .h).bind fun _ => Quiet.h.bind fun _ => q_add.bind fun _ => .pure) .pure) fun _ => .pure
theorem sparse_inj (G : Good E C) : ∀ {d : Nat} {l m : List W} {r}, Ok E C (SparseTrees.sparse .ys d l) r → Ok E C (SparseTrees.sparse .ys d m) r → l.length ≤ 2 ^ d → m.length ≤ 2 ^ d →
    (∀ x ∈ l, ¬ Hs E C .em [] x) → (∀ x ∈ m, ¬ Hs E C .em [] x) → l = m
  | _, [], [], _, _, _, _, _, _, _ => rfl
  | 0, [], _ :: _, _, a, b, _, _, _, k => (k _ List.mem_cons_self (ok_pure.mp b ▸ ok_h.mp a)).elim
  | 0, _ :: _, [], _, a, b, _, _, k, _ => (k _ List.mem_cons_self (ok_pure.mp a ▸ ok_h.mp b)).elim
  | 0, _ :: l, _ :: m, _, a, b, p, q, _, _ => by
    cases ok_pure.mp a; cases ok_pure.mp b
    rw [List.eq_nil_of_length_eq_zero (l := l) (by simpa using p), List.eq_nil_of_length_eq_zero (l := m) (by simpa using q)]
  | d + 1, [], _ :: _, _, a, b, _, _, _, _ => by simp only [SparseTrees.sparse, ok_bind, ok_h] at a b; obtain ⟨_, _, _, _, b⟩ := b; cases (G.hs a b).1
  | d + 1, _ :: _, [], _, a, b, _, _, _, _ => by simp only [SparseTrees.sparse, ok_bind, ok_h] at a b; obtain ⟨_, _, _, _, a⟩ := a; cases (G.hs a b).1
  | d + 1, x :: l, y :: m, _, a, b, p, q, j, k => by
    simp only [SparseTrees.sparse, ok_bind, ok_h] at a b
    obtain ⟨_, a1, _, a2, a⟩ := a; obtain ⟨_, b1, _, b2, b⟩ := b
    cases (G.hs a b).2
    rw [← List.take_append_drop (2 ^ d) (x :: l), ← List.take_append_drop (2 ^ d) (y :: m),
      sparse_inj G a1 b1 (List.length_take_le ..) (List.length_take_le ..) (fun z h => j z (List.mem_of_mem_take h)) fun z h => k z (List.mem_of_mem_take h),
      sparse_inj G a2 b2 (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega) (fun z h => j z (List.mem_of_mem_drop h)) fun z h => k z (List.mem_of_mem_drop h)]
/-- From entry lo to anchor a: earlier positions, words, anchors named. -/
inductive Ch (c : Cfg) (E : Env) (C : Ev → Prop) (lo : W) : W → List W → List W → List W → Prop
  | ent : Ch c E C lo lo [] [] [lo]
  | st {a p w b y n l a'} : Ch c E C lo a p w b → Hs E C .st [a, y, n] a' → Ok E C (name c .tg l) n → Ch c E C lo a' (p ++ [a]) (w ++ l) b
  | zb {a p w b r a'} : Ch c E C lo a p w b → (p ++ [a]).length ≤ 2 ^ c.dj → Ok E C (SparseTrees.sparse .ys c.dj (p ++ [a])) r → Hs E C .zb [r] a' →
      Ch c E C lo a' (p ++ [a]) w (a' :: b)
theorem Ch.em (G : Good E C) {lo a p w b m} (he : Hs E C .ep m lo) (h1 : Ch c E C lo a p w b) : ∀ x ∈ p ++ [a], ¬ Hs E C .em [] x := by
  induction h1 with
  | ent => exact fun x hx k => by cases List.mem_singleton.mp hx; cases (G.hs he k).1
  | st _ q _ ih | zb _ _ _ q ih => exact fun x hx k => (List.mem_append.mp hx).elim (ih x · k) fun hx => by cases List.mem_singleton.mp hx; cases (G.hs q k).1
theorem Ch.inj (G : Good E C) (hc : c.Ok) {lo lo' a p w b m m'} (he : Hs E C .ep m lo) (he' : Hs E C .ep m' lo') (h1 : Ch c E C lo a p w b) :
    ∀ {p' w' b'}, Ch c E C lo' a p' w' b' → lo = lo' ∧ p = p' ∧ w = w' ∧ b = b' := by
  induction h1 with
  | ent => intro _ _ _ k; cases k with
    | ent => exact ⟨rfl, rfl, rfl, rfl⟩ | st _ q | zb _ _ _ q => cases (G.hs he q).1
  | st _ q n ih => intro _ _ _ k; cases k with
    | ent => cases (G.hs he' q).1
    | zb _ _ _ q' => cases (G.hs q q').1
    | st k q' n' =>
      cases (G.hs q q').2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih k
      exact ⟨rfl, rfl, by rw [← (name_op n).2.1, ← (name_op n').2.1, op_inj G hc (name_op n).1 (name_op n').1], rfl⟩
  | zb j l r q ih => intro _ _ _ k; cases k with
    | ent => cases (G.hs he' q).1
    | st _ q' => cases (G.hs q q').1
    | zb k l' r' q' =>
      cases (G.hs q q').2
      cases (List.append_inj' (sparse_inj G r r' l l' (j.em G he) (k.em G he')) rfl).2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih k
      exact ⟨rfl, rfl, rfl, rfl⟩
theorem Ch.sts {lo y b} : ∀ {l : List (W × List W)} {a p w v}, Ch c E C lo a p w b → (∀ x ∈ l, Ok E C (name c .tg x.2) x.1) →
    Ok E C (l.foldlM (fun t x => do let a ← h .st [t.1, y, x.1]; pure (a, t.2 ++ [a])) (a, p ++ [a])) v →
    ∃ q, v.2 = q ++ [v.1] ∧ q.length = p.length + l.length ∧ Ch c E C lo v.1 q (w ++ l.flatMap (·.2)) b
  | [], _, _, _, _, k, _, q => by cases ok_foldlM_nil.mp q; exact ⟨_, rfl, rfl, by simpa using k⟩
  | x :: l, _, _, _, _, k, n, q => by
    simp only [ok_foldlM_cons, ok_bind, ok_h, ok_pure] at q
    obtain ⟨_, ⟨_, a, rfl⟩, q⟩ := q
    obtain ⟨r, b1, b2, b3⟩ := (k.st a (n x List.mem_cons_self)).sts (fun x m => n x (List.mem_cons_of_mem _ m)) q
    exact ⟨r, b1, by simp at b2 ⊢; omega, by simpa using b3⟩
end PrimeDesign.PrunedValidator
