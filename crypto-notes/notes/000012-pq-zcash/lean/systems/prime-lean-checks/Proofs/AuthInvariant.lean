import Proofs.AuthsObject
import Proofs.Lists
/-! Signing and AuthWalk keep the invariant. -/
namespace PrimeDesign
variable {c : Cfg} {Hi : Hist} {E : Env} {C : Ev → Prop}
theorem all2_right {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h1 : All2 R l m) {b : β} (hb : b ∈ m) : ∃ a ∈ l, R a b := by
  induction h1 with
  | nil => cases hb
  | cons h2 _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h2⟩
    · obtain ⟨a, ha, h3⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ ha, h3⟩
theorem all2_left {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h1 : All2 R l m) {a : α} (ha : a ∈ l) : ∃ b ∈ m, R a b := by
  induction h1 with
  | nil => cases ha
  | cons h2 _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h2⟩
    · obtain ⟨a, ha, h3⟩ := ih ha; exact ⟨a, List.mem_cons_of_mem _ ha, h3⟩
theorem links_append {s r : W} {l m : List Link} : Ok E C (links s (l ++ m)) r ↔ ∃ t, Ok E C (links s l) t ∧ Ok E C (links t m) r := ok_foldlM_append
theorem all2_append {α β : Type} {R : α → β → Prop} {l l' : List α} {m m' : List β} (h1 : All2 R l m) (h2 : All2 R l' m') : All2 R (l ++ l') (m ++ m') := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih
theorem all2_mapA {α β γ : Type} {R : γ → β → Prop} {f : α → γ} {l : List α} {m : List β} (h1 : All2 (fun a b => R (f a) b) l m) : All2 R (l.map f) m := by
  induction h1 with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih
theorem all2_perm {α β : Type} {R : α → β → Prop} {m m' : List β} (h : m.Perm m') : ∀ {l : List α}, All2 R l m → ∃ l', l.Perm l' ∧ All2 R l' m' := by
  induction h with
  | nil => exact fun h => ⟨_, .refl _, h⟩
  | cons x _ ih => intro l h; cases h with | cons h1 h2 => obtain ⟨l', h3, h4⟩ := ih h2; exact ⟨_, h3.cons _, .cons h1 h4⟩
  | swap x y l => intro l h; cases h with | cons h1 h2 => cases h2 with | cons h2 h3 => exact ⟨_, .swap .., .cons h2 (.cons h1 h3)⟩
  | trans _ _ ih ih' => intro l h; obtain ⟨_, h1, h2⟩ := ih h; obtain ⟨_, h3, h4⟩ := ih' h2; exact ⟨_, h1.trans h3, h4⟩
theorem Done.nil : Done E C 0 [] := ⟨[], [], nofun, .nil, .nil, .refl _⟩
theorem Done.root {last : W} {as : List W} (h1 : Done E C last as) : ∀ r ∈ as, ∃ m w, Ok E C (aRoot m w) r := fun r hr =>
  let ⟨_, _, _, _, a2, a3⟩ := h1; let ⟨p, _, h⟩ := all2_right a2 (a3.symm.subset hr); ⟨p.1, p.2, h⟩
theorem aroot_inj (G : Good E C) {m m' r : W} {x y : Link} (h1 : Ok E C (aRoot m x) r) (h2 : Ok E C (aRoot m' y) r) : m = m' ∧ x = y := by
  obtain ⟨e1, e2⟩ := G.hs (ok_h.mp h1) (ok_h.mp h2)
  simp only [List.cons.injEq, and_true] at e2
  refine ⟨e2.2, Prod.ext ?_ e2.1⟩
  revert e1; cases x.1 <;> cases y.1 <;> simp
theorem Done.covered (G : Good E C) {last : W} {as rs : List W} {m : W} {ls : List Link} (h1 : Done E C last as) (h2 : as.Perm rs)
    (h3 : All2 (fun w r => Ok E C (aRoot m w) r) ls rs) : Covered E C m ls := by
  obtain ⟨cs, _, a1, a0, a2, a3⟩ := h1
  obtain ⟨l', b1, b2⟩ := all2_perm (a3.trans h2) a2
  have e : l' = ls.map (m, ·) := by
    simpa using (All2.map_eq (f := id) (g := fun w => (m, w))).mp ((b2.comp h3).imp fun p w ⟨_, h, h'⟩ => Prod.ext (aroot_inj G h h').1 (aroot_inj G h h').2)
  subst e
  have em : ∀ x ∈ cs, m = x.1 := fun x hx => by
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (a1 x hx).1.1
    obtain ⟨_, _, e⟩ := List.mem_map.mp (b1.subset (List.mem_flatMap.mpr ⟨x, hx, List.mem_map_of_mem hw⟩))
    exact (Prod.mk.inj e).1
  refine ⟨cs.map (·.2), fun y hy => ?_, ?_, by simpa [flat, List.map_flatMap, List.flatMap_map, Function.comp_def] using b1.map (·.2)⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact em x hx ▸ (a1 x hx).1
  · rw [List.map_map]
    exact List.pairwise_map.mpr (a0.imp_of_mem fun hx hy h => h ((em _ hx).symm.trans (em _ hy)))
/-- The authority join. -/
theorem Done.join (G : Good E C) {last o : W} {O} {as : List W} (h1 : Done E C last as) (h2 : AuthsO E C 0 o O) (h3 : swap last < swap o) :
    ∃ l, O l ∧ Done E C o (as ++ l) := by
  obtain ⟨cs, qs, a1, a0, a2, a3⟩ := h1
  obtain ⟨avk, m, l, rs, b1, b2, b4, ⟨_, b5⟩ | ⟨_, _, _, _, _, h, _⟩ | ⟨_, h, _⟩⟩ := h2
  · refine ⟨rs, b2, cs ++ [(m, avk, l)], qs ++ rs, fun x hx => ?_, List.pairwise_append.mpr ⟨a0, by simp, fun x hx y hy e1 e2 => ?_⟩,
      by simpa [flat] using all2_append a2 (all2_mapA (f := (m, ·)) b4), a3.append_right _⟩
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨h4, o', h5, h6⟩ := a1 x hx
        exact ⟨h4, o', h5, BitVec.le_trans h6 (BitVec.le_of_lt h3)⟩
      · cases List.mem_singleton.mp hx; exact ⟨b5, o, b1, BitVec.le_refl _⟩
    · cases List.mem_singleton.mp hy
      obtain ⟨_, o', h5, h6⟩ := a1 x hx
      rw [e1, e2] at h5
      cases h5.fn b1
      exact BitVec.not_lt.mpr h6 h3
  · exact absurd rfl (G.ne0 h)
  · exact absurd rfl (G.ne0 h)
theorem sign_test (G : Good E C) {x : Sign} {avk : W} (h1 : Ok E C x.test avk) : x.next ≤ 16 ∧ x.left < 2 ^ 64 ∧ x.place < 16 ∧
    (x.left = x.t ∨ Counted E C avk x.m x.cl x.next x.left → Counted E C avk x.m x.cl (x.place + 1) (x.left - 1)) := by
  simp only [Sign.test, ok_bind, ok_h, ok_need, ok_sig, ok_pure] at h1
  obtain ⟨avk, h0, _, ⟨b1, b2, b3, b4, b5, b6, b7⟩, lf, h4, _, h5, _, rfl, M, h6, _, ⟨_, h7, _⟩, rfl⟩ := h1
  refine ⟨by omega, by omega, b6, fun hs => ?_⟩
  obtain ⟨ps, p1, p2, p3⟩ : ∃ ps : List (Nat × Str × W), ps.length + x.left = x.t ∧ ps.Pairwise (·.1 < ·.1) ∧ ∀ p ∈ ps, p.1 < x.next ∧ p.1 < 16 ∧
      C (.sig x.alg p.2.1 M) ∧ ∃ lf sibs, Ok E C (leaf p.2) lf ∧ sibs.length = 4 ∧ Ok E C (path .kn lf p.1 sibs) x.kr := by
    rcases hs with h3 | ⟨alg, t, kr, hv, M', ps, g1, g2, g3, g4, g5⟩
    · exact ⟨[], by simp [h3], .nil, nofun⟩
    · have e := (G.hs h0 g1).2
      simp only [List.cons.injEq, and_true] at e
      obtain ⟨e1, e2, rfl, rfl⟩ := e
      cases num_inj (by omega) (by omega) e1
      cases num_inj (by omega) (by omega) e2
      cases h6.fn g4
      exact ⟨ps, g5⟩
  refine ⟨x.alg, x.t, x.kr, x.hv, M, ps ++ [(x.place, x.key)], h0, b1, b2, h6, by simp; omega, ?_, fun p hp => ?_⟩
  · refine List.pairwise_append.mpr ⟨p2, by simp, fun a ha b hb => ?_⟩
    cases List.mem_singleton.mp hb
    have := (p3 a ha).1; show a.1 < x.place; omega
  · rcases List.mem_append.mp hp with hp | hp
    · exact ⟨by have := (p3 p hp).1; omega, (p3 p hp).2⟩
    · cases List.mem_singleton.mp hp
      exact ⟨Nat.lt_succ_self _, b6, h7, lf, x.sibs, h4, b7, h5⟩
theorem sign_run (G : Good E C) {x : Sign} {y : W × W × W} (h1 : Ok E C x.run y) : ∃ avk, x.next ≤ 16 ∧ x.left < 2 ^ 64 ∧
    Hs E C .sg [avk, x.m, x.cl, num x.next, num x.left] y.1 ∧ Hs E C .on [avk, x.m] y.2.2 ∧
    (x.left = x.t ∨ Counted E C avk x.m x.cl x.next x.left → AState E C avk x.m y.2.1 []) := by
  simp only [Sign.run, ok_bind, ok_h, ok_pure] at h1
  obtain ⟨avk, h0, s, h2, s', h8, o, h9, rfl⟩ := h1
  obtain ⟨b1, b2, b3, b4⟩ := sign_test G h0
  exact ⟨avk, b1, b2, h2, h9, fun hs => .inr (.inl ⟨x.cl, _, _, by omega, by omega, h8, b4 hs, rfl⟩)⟩
theorem AuthsO.counted (G : Good E C) {s on O avk m cl n} (hi : AuthsO E C s on O) (hn : n ≤ 16) (h3 : Hs E C .sg [avk, m, cl, num n, 1] s) : Counted E C avk m cl n 1 := by
  obtain ⟨avk', m, l, rs, b1, b2, b4, ⟨h, _⟩ | ⟨cl, n, k, _, _, h, h', rfl⟩ | ⟨_, h, _⟩⟩ := hi
  · exact absurd h (G.ne0 h3)
  · have e := (G.hs h3 h).2
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl, e1, e2⟩ := e
    cases num_inj (by omega) (by omega) e1
    cases num_inj (a := 1) (by omega) (by omega) e2
    exact h'
  · cases (G.hs h3 h).1
/-- The last signature and the whole walk. -/
theorem finish_inv (G : Good E C) {x : Sign} {avk l} {o : Obj Hi} (h0 : Ok E C x.test avk) (hs : x.t = 1 ∨ Counted E C avk x.m x.cl x.next 1)
    (h1 : Ok E C (finish x avk l) o) : ∃ on ps, o = .loose (.auths 0 on 0) ps ∧ AuthsO E C 0 on (Sums c E C ps) := by
  simp only [finish, opens, ok_bind, ok_h, ok_need, ok_pure, ok_mapM] at h1
  obtain ⟨ws, h2, z, hz, _, h3, _, ⟨e, n, rfl⟩, on, h4, rs, h6, rfl⟩ := h1
  have k := (sign_test G h0).2.2.2 (e ▸ hs.imp Eq.symm id)
  rw [e] at k
  refine ⟨on, _, rfl, avk, _, ws, rs, h4, .words fun z => let ⟨_, _, h⟩ := all2_right h6 z; G.ne0 (ok_h.mp h) rfl, h6, .inl ⟨rfl,
    fun e => n (List.eq_nil_of_length_eq_zero (h2.len.trans (congrArg List.length e))), z, hz, _, _, h3, k, fun w hw => ?_⟩⟩
  obtain ⟨z, _, au, k1, r, k2, rfl⟩ := all2_right h2 hw
  exact ⟨_, au, _, k1, k2⟩
theorem sign_new (G : Good E C) {x : Sign} {y} {O : List W → Prop} (h1 : Ok E C x.run y) (h2 : x.left = x.t) (h3 : O []) : AuthsO E C y.2.1 y.2.2 O := by
  obtain ⟨avk, _, _, _, h4, h5⟩ := sign_run G h1
  exact ⟨avk, _, [], [], h4, h3, .nil, h5 (.inl h2)⟩
theorem sign_inv (G : Good E C) {x : Sign} {y : W × W × W} {on O} (hi : AuthsO E C y.1 on O) (h1 : Ok E C x.run y) : AuthsO E C y.2.1 on O := by
  obtain ⟨avk, _, _, h3, _, h5⟩ := sign_run G h1
  obtain ⟨avk', m, l, rs, b1, b2, b4, ⟨h, _⟩ | ⟨cl, n, k, _, _, h, h', rfl⟩ | ⟨_, h, _⟩⟩ := hi
  · exact absurd h (G.ne0 h3)
  · have e := (G.hs h3 h).2
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl, e1, e2⟩ := e
    cases num_inj (by omega) (by omega) e1
    cases num_inj (by omega) (by omega) e2
    exact ⟨avk, _, [], rs, b1, b2, b4, h5 (.inr h')⟩
  · cases (G.hs h3 h).1
theorem walk_inv (G : Good E C) {avk m rest s on : W} {first : Option W} {l : List (Bool × W × W)} {O O' : List W → Prop} {y}
    (hi : AuthsO E C s on O) (h1 : Ok E C (walk avk m first rest l s) y) (hO : 0 ∉ y.1 → ∀ qs, O qs → O' (y.1 ++ qs)) : AuthsO E C y.2 on O' := by
  have key : ∃ ws cur, All2 (fun (y : Bool × W × W) (w : Link) => ∃ au, Hs E C .ak [avk, y.2.2] au ∧ ∃ r, Hs E C (if y.1 then .fcw else .rk) [y.2.1, au] r ∧ (y.1, r) = w) l ws ∧
      Ok E C (links rest ws) cur ∧ l ≠ [] ∧ ((∃ p, Hs E C .sg [avk, m, cur, p, 0] s) ∨ Hs E C .wk [avk, m, cur] s) ∧
      All2 (fun w r => Ok E C (aRoot m w) r) ws y.1 ∧ ((y.2 = 0 ∧ Hs E C .c0 [] rest) ∨ Hs E C .wk [avk, m, rest] y.2) := by
    cases first <;> simp only [walk, opens, ok_bind, ok_h, ok_need, ok_ite, ok_pure, ok_mapM] at h1
    all_goals
      obtain ⟨ws, h2, cur, h3, _, h4, _, ⟨h0, _, rfl⟩, rs, h6, _, hz, h8⟩ := h1
      rcases h8 with ⟨rfl, s', rfl, rfl⟩ | ⟨_, s', h8, rfl⟩
    · exact ⟨ws, cur, h2, h3, h0, .inr h4, h6, .inl ⟨rfl, hz⟩⟩
    · exact ⟨ws, cur, h2, h3, h0, .inr h4, h6, .inr h8⟩
    · exact ⟨ws, cur, h2, h3, h0, .inl ⟨_, h4⟩, h6, .inl ⟨rfl, hz⟩⟩
    · exact ⟨ws, cur, h2, h3, h0, .inl ⟨_, h4⟩, h6, .inr h8⟩
  obtain ⟨ws, cur, h2, h3, h0, h4, h6, h8⟩ := key
  have h5 : s ≠ 0 := h4.elim (fun ⟨_, h⟩ => G.ne0 h) G.ne0
  obtain ⟨avk', m', l', qs, i0, i1, g4, i4⟩ := hi
  obtain ⟨rfl, rfl, cl, next, g1, g2, g3⟩ : avk = avk' ∧ m = m' ∧ Part' E C avk' m' cur l' := by
    rcases i4 with g | ⟨cl, next, left, c1, c2, g, g', rfl⟩ | ⟨cur', g, g'⟩
    · exact absurd g.1 h5
    · rcases h4 with ⟨p, h4⟩ | h4
      · have e := (G.hs h4 g).2
        simp only [List.cons.injEq, and_true] at e
        obtain ⟨rfl, rfl, rfl, _, e2⟩ := e
        cases num_inj (a := 0) (by omega) (by omega) e2
        exact ⟨rfl, rfl, _, next, by simp [links], g', nofun⟩
      · cases (G.hs h4 g).1
    · rcases h4 with ⟨p, h4⟩ | h4
      · cases (G.hs h4 g).1
      · have e := (G.hs h4 g).2
        simp only [List.cons.injEq, and_true] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨rfl, rfl, g'⟩
  have g5 : Part' E C avk m rest (ws ++ l') := ⟨cl, next, links_append.mpr ⟨_, h3, g1⟩, g2, fun w hw => (List.mem_append.mp hw).elim (fun hw => by
    obtain ⟨z, _, au, k1, r, k2, rfl⟩ := all2_right h2 hw
    exact ⟨_, au, _, k1, k2⟩) (g3 w)⟩
  refine ⟨avk, m, _, _, i0, hO (fun z => let ⟨_, _, h⟩ := all2_right h6 z; G.ne0 (ok_h.mp h) rfl) _ i1, all2_append h6 g4, ?_⟩
  rcases h8 with ⟨e0, hz⟩ | h8
  · exact .inl ⟨e0, fun e => h0 (List.eq_nil_of_length_eq_zero (h2.len.trans (congrArg List.length (List.append_eq_nil_iff.mp e).1))), _, hz, g5⟩
  · exact .inr (.inr ⟨_, h8, g5⟩)
end PrimeDesign
