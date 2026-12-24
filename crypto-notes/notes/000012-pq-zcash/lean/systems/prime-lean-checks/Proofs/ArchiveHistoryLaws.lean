import Proofs.ArchiveEpochs
import Proofs.TreeGrowth
import Proofs.TreeFileLaws
import LedgerSpec.TickHistory
/-! The history of files meets the laws. -/
namespace PrimeDesign.FileHist
open BuilderHist
section
variable (c : Cfg) (E : Env) (C : Ev → Prop) (B : List Blk)
inductive Pos (l : Nat) : W → Nat → Prop
  | gen {a} : Hs E C .ep [0, num 0] a → Pos l a 0
  | st {a e x a'} : Pos l a e → Real B x → x.1 < l → c.ep x.1 = e → Hs E C .st [a, num e, x.2.1] a' → Pos l a' e
  | sh {a e r lo ws z} : Pos l a e → Pos l lo e → Ok E C (SparseTrees.file ws) r → (∀ x ∈ ws, ∃ t, t < l ∧ c.ep t = e ∧ Filed B t x) →
      (∀ t x, c.ep t = e → Filed B t x → x ∈ ws) → Hs E C .ez [a, num e, r, lo] z → Pos l z e
  | zb {e P r b} : e < 2 ^ 256 → (∀ x ∈ P, Pos l x e) → Ok E C (SparseTrees.sparse .ys c.dj P) r → Hs E C .zb [r] b → Pos l b e
  | ep {z e a'} : Pos l z e → e + 1 < 2 ^ 256 → Hs E C .ep [z, num (e + 1)] a' → Pos l a' (e + 1)
structure Keep (l n : Nat) (s : St) : Prop where
  a : Pos c E C B l s.a (c.ep n)
  lo : Pos c E C B l s.lo (c.ep n)
  pos : ∀ x ∈ s.pos, Pos c E C B l x (c.ep n)
  words : ∀ x, x ∈ s.words ↔ ∃ t, t < n ∧ c.ep t = c.ep n ∧ Filed B t x
  seen : ∀ y ∈ s.seen, Pos c E C B l y.2 y.1 ∧ y.1 ≤ c.ep n
end
variable {c : Cfg} {E : Env} {C : Ev → Prop} {B : List Blk} {l : Nat}
theorem Pos.lt {a e} (p : Pos c E C B l a e) : e < 2 ^ 256 := by
  induction p with
  | gen => omega
  | st _ _ _ _ _ ih => exact ih
  | sh _ _ _ _ _ _ ih => exact ih
  | zb h1 => exact h1
  | ep _ h1 => exact h1
theorem Pos.inv_st (G : Good E C) {a a' n e e'} (p : Pos c E C B l a' e') (h1 : Hs E C .st [a, num e, n] a') (he : e < 2 ^ 256) :
    e' = e ∧ Pos c E C B l a e ∧ ∃ x, Real B x ∧ x.1 < l ∧ c.ep x.1 = e ∧ x.2.1 = n := by
  cases p with
  | gen h2 => cases (G.hs h1 h2).1
  | zb _ _ _ h2 => cases (G.hs h1 h2).1
  | sh _ _ _ _ _ h2 => cases (G.hs h1 h2).1
  | ep _ _ h2 => cases (G.hs h1 h2).1
  | st q r s t h2 =>
    have := (G.hs h1 h2).2
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, e1, rfl⟩ := this
    obtain rfl := num_inj he q.lt e1
    exact ⟨rfl, q, _, r, s, t, rfl⟩
theorem Pos.inv_ep (G : Good E C) {a a' e e'} (p : Pos c E C B l a' e') (h1 : Hs E C .ep [a, num (e + 1)] a') (he : e < 2 ^ 32) :
    e' = e + 1 ∧ Pos c E C B l a e := by
  cases p with
  | zb _ _ _ h2 => cases (G.hs h1 h2).1
  | st _ _ _ _ h2 => cases (G.hs h1 h2).1
  | sh _ _ _ _ _ h2 => cases (G.hs h1 h2).1
  | gen h2 =>
    have := (G.hs h1 h2).2
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, this⟩ := this
    have := num_inj (by omega) (by omega) this
    omega
  | ep q s h2 =>
    have := (G.hs h1 h2).2
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, e1⟩ := this
    cases Nat.succ.inj (num_inj (by omega) s e1)
    exact ⟨rfl, q⟩
theorem shut_hs {a e r lo z} (h1 : Ok E C (shut c a e r lo) z) : e ≤ c.emax ∧ Hs E C .ez [a, num e, r, lo] z := by
  simpa only [shut, ok_bind, ok_need, ok_h, exists_const] using h1
theorem Pos.inv_sh (G : Good E C) {a z r lo e e'} (p : Pos c E C B l z e') (h0 : Ok E C (shut c a e r lo) z) : e' = e ∧ Pos c E C B l a e ∧ Pos c E C B l lo e ∧
    ∃ ws, Ok E C (SparseTrees.file ws) r ∧ (∀ x ∈ ws, ∃ t, t < l ∧ c.ep t = e ∧ Filed B t x) ∧ ∀ t x, c.ep t = e → Filed B t x → x ∈ ws := by
  obtain ⟨he, h1⟩ := shut_hs h0
  have := emax_lt (c := c)
  cases p with
  | zb _ _ _ h2 => cases (G.hs h1 h2).1
  | gen h2 => cases (G.hs h1 h2).1
  | st _ _ _ _ h2 => cases (G.hs h1 h2).1
  | ep _ _ h2 => cases (G.hs h1 h2).1
  | sh j0 j1 j3 j4 j5 h2 =>
    have e := (G.hs h1 h2).2
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, e, rfl, rfl⟩ := e
    cases num_inj (by omega) j0.lt e
    exact ⟨rfl, j0, j1, _, j3, j4, j5⟩
theorem fold_pos {t : Nat} (ht : t < l) : ∀ {b : List (W × List W)} {u u' : W × List W}, (∀ x ∈ b, Real B (t, x)) → (∀ x ∈ u.1 :: u.2, Pos c E C B l x (c.ep t)) →
    Ok E C (b.foldlM (fun u x => do let a ← h .st [u.1, num (c.ep t), x.1]; pure (a, u.2 ++ [a])) u) u' → ∀ x ∈ u'.1 :: u'.2, Pos c E C B l x (c.ep t)
  | [], a, a', _, p, h1 => ok_foldlM_nil.mp h1 ▸ p
  | y :: b, a, a', hr, p, h1 => by
    simp only [ok_foldlM_cons, ok_h, ok_bind, ok_pure] at h1
    obtain ⟨_, ⟨d, h2, rfl⟩, h3⟩ := h1
    have q := (p _ List.mem_cons_self).st (x := (t, y)) (hr y List.mem_cons_self) ht rfl h2
    refine fold_pos ht (fun x hx => hr x (List.mem_cons_of_mem _ hx)) (fun x hx => ?_) h3
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact q
    · exact p x (List.mem_cons_of_mem _ hx)
    · exact q
theorem run_keep {B0 : List Blk} {s : (histFile c).St} (r : Run c (histFile c) E C B0 s) : B0 <+: B → B0.length ≤ l → Keep c E C B l B0.length s := by
  induction r with
  | nil h1 =>
    intro _ _
    obtain ⟨a, h0, h2⟩ := (ok_bind (β := St)).mp h1
    cases ok_pure.mp h2
    have z : c.ep ([] : List Blk).length = 0 := by simp [Cfg.ep]
    have p : Pos c E C B l a 0 := .gen (ok_h.mp h0)
    have p' : Pos c E C B l a (c.ep ([] : List Blk).length) := by rw [z]; exact p
    exact ⟨p', p', fun x hx => List.mem_singleton.mp hx ▸ p', by simp, fun y hy => by cases List.mem_singleton.mp hy; exact ⟨p, Nat.le_of_eq z.symm⟩⟩
  | @snoc B0 s b s' _ hn _ h1 ih =>
    intro hp hl
    rw [List.length_append, List.length_singleton] at hl ⊢
    have I := ih ((List.prefix_append _ _).trans hp) (by omega)
    have hb : B[B0.length]? = some b := by obtain ⟨t, rfl⟩ := hp; simp
    generalize B0.length = n at *
    obtain ⟨z1, z2, z3, z4, z5⟩ := s'
    replace h1 : Ok E C (tick c s n b) (⟨z1, z2, z3, z4, z5⟩ : St) := h1
    show Keep c E C B l (n + 1) (⟨z1, z2, z3, z4, z5⟩ : St)
    generalize (⟨z1, z2, z3, z4, z5⟩ : St) = s' at h1 ⊢
    simp only [tick, ok_bind, ok_pure, ok_ite, ok_h] at h1
    obtain ⟨a0, h1, a, h0, h2⟩ := h1
    have p0 := fold_pos (l := l) (by omega) (fun x hx => ⟨b, hb, hx⟩) (List.forall_mem_cons.mpr ⟨I.a, I.pos⟩) h1
    have ⟨p, pp⟩ : Pos c E C B l a.1 (c.ep n) ∧ ∀ x ∈ a.2, Pos c E C B l x (c.ep n) := by
      obtain ⟨p1, p2⟩ := List.forall_mem_cons.mp p0
      rcases h0 with ⟨_, rfl⟩ | ⟨_, r, k1, d, k2, rfl⟩
      · exact ⟨p1, p2⟩
      · have q := Pos.zb p1.lt p2 k1 k2
        exact ⟨q, fun x hx => (List.mem_append.mp hx).elim (p2 x) fun hx => List.mem_singleton.mp hx ▸ q⟩
    have e1 : c.ep (n + 1) ≤ c.ep n + 1 := ep_step (c := c) (n + 1)
    have e3 := ep_le (c := c) n
    have e4 : c.ep n ≤ c.ep (n + 1) := ep_mono (Nat.le_succ n)
    have ws : ∀ x, x ∈ s.words ++ b.flatMap (·.2) ↔ ∃ t, t < n + 1 ∧ c.ep t = c.ep n ∧ Filed B t x := fun x => by
      rw [List.mem_append, I.words]
      constructor
      · rintro (⟨t, u, v⟩ | u)
        · exact ⟨t, by omega, v⟩
        · exact ⟨n, by omega, rfl, b, hb, u⟩
      · rintro ⟨t, u, v, w⟩
        by_cases k : t = n
        · subst k; obtain ⟨b', w1, w2⟩ := w; cases hb.symm.trans w1; exact .inr w2
        · exact .inl ⟨t, by omega, v, w⟩
    rcases h2 with ⟨u, r, h2, z, h4, a', h3, rfl⟩ | ⟨u, rfl⟩
    · have e : c.ep (n + 1) = c.ep n + 1 := by omega
      have q : Pos c E C B l a' (c.ep n + 1) := (p.sh I.lo h2 (fun x hx => let ⟨t, u, v⟩ := (ws x).mp hx; ⟨t, by omega, v⟩)
        (fun t x v w => (ws x).mpr ⟨t, Nat.lt_of_not_le fun k => by have := ep_mono (c := c) k; omega, v, w⟩) (shut_hs h4).2).ep (by omega) h3
      refine ⟨e ▸ q, e ▸ q, fun x hx => List.mem_singleton.mp hx ▸ e ▸ q, fun x => ⟨nofun, fun ⟨t, v, w, _⟩ => by have := ep_mono (c := c) (show t ≤ n by omega); omega⟩, ?_⟩
      simp only [List.mem_cons]
      rintro y (rfl | rfl | hy)
      · exact ⟨q, Nat.le_of_eq e.symm⟩
      · exact ⟨p, e4⟩
      · exact ⟨(I.seen y hy).1, Nat.le_trans (I.seen y hy).2 e4⟩
    · have e : c.ep (n + 1) = c.ep n := by omega
      refine ⟨e ▸ p, e ▸ I.lo, e ▸ pp, e ▸ ws, ?_⟩
      simp only [List.mem_cons]
      rintro y (rfl | hy)
      · exact ⟨p, e4⟩
      · exact ⟨(I.seen y hy).1, Nat.le_trans (I.seen y hy).2 e4⟩
theorem lift_ok (G : Good E C) {o w a a' e} (h0 : Ok E C (lift c o w a) a') (p : Pos c E C B l a' e) : Pos c E C B l a e := by
  cases w <;> simp only [lift, ok_fail, ok_bind, ok_h] at h0
  · obtain ⟨r, k, h1⟩ := h0
    cases p with
    | gen h2 | st _ _ _ _ h2 | ep _ _ h2 | sh _ _ _ _ _ h2 => cases (G.hs h1 h2).1
    | zb _ j1 j2 h2 => cases (G.hs h1 h2).2; exact j1 _ (List.mem_of_getElem? (SparseTrees.root_ok G (by decide) j2 k))
  · exact (p.inv_sh G h0).1 ▸ (p.inv_sh G h0).2.1
theorem born_ok (G : Good E C) (hc : c.Ok) (N : Named c E C B) {w cm e0 e a e'} (h1 : Ok E C (born c w cm e0) (e, a)) (p : Pos c E C B l a e') :
    e = e' ∧ e ≤ e0 ∧ ∃ t, t < l ∧ c.ep t = e0 ∧ Filed B t cm := by
  have := emax_lt (c := c)
  unfold born at h1
  split at h1 <;> simp only [ok_bind, ok_need, ok_pure, ok_fail, ok_h, exists_const, Prod.mk.injEq] at h1
  obtain ⟨⟨h2, _⟩, n, h3, _, h4, rfl, rfl⟩ := h1
  obtain ⟨rfl, _, x, r, s, e1, rfl⟩ := p.inv_st G h4 (by omega)
  have o := name_op (N x r)
  exact ⟨rfl, Nat.le_refl _, x.1, s, e1, filed_iff.mpr ⟨x.2, r, o.2.1 ▸ pth_mem G hc o.1 h3⟩⟩
theorem look_ok (G : Good E C) {ab : Bool} {o w x y e'} (h1 : Ok E C (look c ab o w x) y) (p : Pos c E C B l y.hi e') :
    e' = y.e + 1 ∧ Pos c E C B l y.lo y.e ∧ if ab then ∀ t, c.ep t = y.e → ¬ Filed B t x else ∃ t, t < l ∧ c.ep t = y.e ∧ Filed B t x := by
  unfold look at h1
  split at h1 <;> simp only [ok_fail, ok_bind, ok_need, ok_h, ok_pure] at h1
  obtain ⟨_, ⟨b1, _, hx⟩, lf, k1, r, k2, z, k4, a, k3, rfl⟩ := h1
  have := emax_lt (c := c)
  obtain ⟨rfl, q⟩ := p.inv_ep G k3 (by omega)
  obtain ⟨_, _, j1, ws, j3, j4, j5⟩ := q.inv_sh G k4
  · have ⟨g1, g2⟩ := SparseTrees.file_leaf G j3 k1 k2
    refine ⟨rfl, j1, ?_⟩
    cases ab
    · exact j4 _ (g2 _ hx.1 hx.2)
    · obtain ⟨hu, hv⟩ : _ < _ ∧ _ < _ := hx
      exact fun t ht hf => g1 _ hu hv (j5 t _ ht hf)
end FileHist
open FileHist in
theorem histFile_ok (c : Cfg) (hc : c.Ok) : HistOK c (histFile c) := fun E C G B _ r => ⟨fun a l e => Pos c E C B l a e, fun _ => True,
  { adm := fun l s e a hl q hs => by
      have := (run_keep (B := B) (l := l) q (List.take_prefix _ _) (List.length_take_le _ _)).seen (e, a) hs
      rwa [List.length_take, Nat.min_eq_left hl] at this
    step := fun _ _ _ _ _ _ _ => trivial
    lift := fun _ _ _ _ _ _ _ h1 t => lift_ok G h1 t
    born := fun _ _ _ _ _ _ _ h1 t => born_ok G hc (BuilderHist.run_name r) h1 t
    absent := fun _ _ _ _ _ _ _ h1 t => look_ok (ab := true) G h1 t
    member := fun _ _ _ _ _ _ _ h1 t => look_ok (ab := false) G h1 t
    cross := fun _ _ _ _ _ h1 he t => (t.inv_ep G (ok_h.mp h1) he).2
    kind := fun o => o.elim
    head := fun o => o.elim }⟩
end PrimeDesign
#print axioms PrimeDesign.histFile_ok
