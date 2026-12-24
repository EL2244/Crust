import Proofs.AuthInvariant
import Proofs.Ids
import Proofs.Lists
import LedgerSpec.Statement
/-! Words fix their openings: accounts, rk, fcw, approval lists. -/
set_option linter.unnecessarySimpa false
namespace PrimeDesign.AuthorityProofs
variable {c : Cfg} {E : Env} {C : Ev → Prop}
theorem ktree_get (G : Good E C) : ∀ {d : Nat} {l m : List W} {r : W}, Ok E C (tree .kn (fun l => pure (l.headD 0)) 1 d l) r →
    Ok E C (tree .kn (fun l => pure (l.headD 0)) 1 d m) r → ∀ i, i < 2 ^ d → l[i]?.getD 0 = m[i]?.getD 0
  | 0, l, m, r, h1, h2, i, hi => by
    simp only [tree, ok_pure] at h1 h2
    have : i = 0 := by simpa using hi
    subst this
    have := h1.trans h2.symm
    cases l <;> cases m <;> simpa using this
  | d + 1, l, m, r, h1, h2, i, hi => by
    simp only [tree, ok_bind, ok_h, Nat.one_mul] at h1 h2
    obtain ⟨a, ha, b, hb, h1⟩ := h1
    obtain ⟨a', ha', b', hb', h2⟩ := h2
    have e := (G.hs h1 h2).2
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    by_cases h : i < 2 ^ d
    · simpa only [List.getElem?_take, h, ite_true] using ktree_get G ha ha' i h
    · have := ktree_get G hb hb' (i - 2 ^ d) (by rw [Nat.pow_succ] at hi; omega)
      rwa [List.getElem?_drop, List.getElem?_drop, show 2 ^ d + (i - 2 ^ d) = i by omega] at this
theorem leaf_ne (G : Good E C) {k : Str × W} {w : W} (h1 : Ok E C (leaf k) w) : w ≠ 0 := G.ne0 (ok_h.mp h1)
theorem leaf_inj (G : Good E C) {k k' : Str × W} {w : W} (h1 : Ok E C (leaf k) w) (h2 : Ok E C (leaf k') w) : k = k' :=
  have e := List.append_inj' (G.hs (ok_h.mp h1) (ok_h.mp h2)).2 rfl
  Prod.ext (pack_inj e.1) (List.cons.inj e.2).1
theorem avk_open {a : Acct} {w : W} (h1 : Ok E C a.avk w) : a.alg < 256 ∧ a.t ≤ 16 ∧ a.ks.length ≤ 16 ∧ ∃ ls kr hv,
    All2 (fun k x => Ok E C (leaf k) x) a.ks ls ∧ Ok E C (tree .kn (fun l => pure (l.headD 0)) 1 4 ls) kr ∧ Hs E C .hv [a.vr] hv ∧
    Hs E C .pol [num a.alg, num a.t, kr, hv] w := by
  simp only [Acct.avk, ok_bind, ok_h, ok_need, ok_mapM] at h1
  obtain ⟨_, h0, ls, h1, kr, h2, hv, h3, h4⟩ := h1
  exact ⟨h0.1, by omega, by omega, ls, kr, hv, h1, h2, h3, h4⟩
theorem avk_wf {a : Acct} {w : W} (h1 : Ok E C a.avk w) : 1 ≤ a.t ∧ (a.ks.map (·.1)).Nodup := by
  simp only [Acct.avk, ok_bind, ok_need] at h1
  obtain ⟨_, h0, _⟩ := h1
  exact ⟨h0.2.1, h0.2.2.2.2.1⟩
theorem avk_inj (G : Good E C) {a b : Acct} {w : W} (h1 : Ok E C a.avk w) (h2 : Ok E C b.avk w) : a = b := by
  obtain ⟨a1, a2, a3, ls, kr, hv, a4, a5, a6, a7⟩ := avk_open h1
  obtain ⟨b1, b2, b3, ls', kr', hv', b4, b5, b6, b7⟩ := avk_open h2
  have e := (G.hs a7 b7).2
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨e1, e2, rfl, rfl⟩ := e
  have e1 := num_inj (by omega) (by omega) e1
  have e2 := num_inj (by omega) (by omega) e2
  have e3 : a.vr = b.vr := by simpa using (G.hs a6 b6).2
  have n1 : ∀ x ∈ ls, x ≠ 0 := fun x hx => let ⟨_, _, h, _⟩ := a4.right x hx; leaf_ne G h
  have n2 : ∀ x ∈ ls', x ≠ 0 := fun x hx => let ⟨_, _, h, _⟩ := b4.right x hx; leaf_ne G h
  have l1 := a4.len; have l2 := b4.len
  have e4 : ls = ls' := List.ext_getElem? fun i => by
    by_cases hi : i < 16
    · have := ktree_get G a5 b5 i hi
      cases h3 : ls[i]? <;> cases h4 : ls'[i]? <;> simp only [h3, h4, Option.getD_none, Option.getD_some] at this
      · rfl
      · exact absurd this.symm (n2 _ (List.mem_of_getElem? h4))
      · exact absurd this (n1 _ (List.mem_of_getElem? h3))
      · rw [this]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  subst e4
  have e5 : a.ks = b.ks := ((a4.comp b4).imp fun _ _ ⟨_, h3, h4⟩ => leaf_inj G h3 h4).eq
  cases a; cases b; simp_all
theorem all2_get {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {m : List β}, All2 R l m → ∀ (i : Nat) b, m[i]? = some b → ∃ a, l[i]? = some a ∧ R a b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons h1 _, 0, _, h => by simp at h; subst h; exact ⟨_, rfl, h1⟩
  | _, _, .cons _ h2, i + 1, b, h => by simpa using all2_get h2 i b (by simpa using h)
theorem rising_sub {α : Type} {ks : List α} : ∀ {ps : List (Nat × α)} {n : Nat}, ps.Pairwise (·.1 < ·.1) → (∀ p ∈ ps, n ≤ p.1 ∧ ks[p.1]? = some p.2) →
    (ps.map (·.2)).Sublist (ks.drop n)
  | [], _, _, _ => List.nil_sublist _
  | p :: ps, n, h1, h2 => by
    obtain ⟨h3, h4⟩ := h2 p List.mem_cons_self
    obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.mp h4
    have ih := rising_sub (n := p.1 + 1) h1.tail fun q hq => ⟨(List.pairwise_cons.mp h1).1 q hq, (h2 q (List.mem_cons_of_mem _ hq)).2⟩
    refine List.Sublist.trans ?_ (List.drop_sublist_drop_left ks h3)
    rw [List.drop_eq_getElem_cons h5, h6]
    exact ih.cons_cons _
/-- A full count under an account's avk is t of its keys. -/
theorem keys_of (G : Good E C) {a : Acct} {avk m cl : W} {n : Nat} (h1 : Ok E C a.avk avk) (h2 : Counted E C avk m cl n 0) :
    ∃ M s, Hs E C .msg [m, cl, avk] M ∧ List.Sublist s a.ks ∧ s.length = a.t ∧ ∀ k ∈ s, C (.sig a.alg k.1 M) := by
  obtain ⟨a1, a2, a3, ls, kr, hv, a4, a5, a6, a7⟩ := avk_open h1
  obtain ⟨alg, t, kr', hv', M, ps, b1, b2, b3, b4, b5, b6, b7⟩ := h2
  have e := (G.hs a7 b1).2
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨e1, e2, rfl, rfl⟩ := e
  cases num_inj (by omega) (by omega) e1
  cases num_inj (by omega) (by omega) e2
  refine ⟨M, ps.map (·.2), b4, rising_sub (n := 0) b6 fun p hp => ⟨Nat.zero_le _, ?_⟩, by simpa using b5, fun k hk => ?_⟩
  · obtain ⟨_, h3, _, lf, sibs, h4, h5, h6⟩ := b7 p hp
    obtain ⟨u, h7, _, h8⟩ := tree_leaf G h5 a5 h6
    have h8 := h8 (by have := a4.len; omega)
    rw [Nat.mod_eq_of_lt (by omega), Nat.one_mul] at h8
    have h9 : ls[p.1]? = some lf := by
      have := leaf_ne G h4
      rw [ok_pure, h8] at h7
      rw [← List.head?_drop]
      cases h : ls.drop p.1 <;> simp_all
    obtain ⟨k, g1, g2⟩ := all2_get a4 _ _ h9
    rw [g1, leaf_inj G g2 h4]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    exact (b7 p hp).2.2.1
theorem links_one {s r : W} {x : Link} : Ok E C (links s [x]) r ↔ Hs E C .c [s, num x.1.toNat, x.2] r := by simp [links]
theorem links_rev (G : Good E C) {z : W} (hz : Hs E C .c0 [] z) : ∀ {l m : List Link} {r : W}, Ok E C (links z l.reverse) r →
    Ok E C (links z m.reverse) r → l = m
  | [], [], _, _, _ => rfl
  | [], y :: m, r, h2, h1 => by
    simp only [List.reverse_cons, links_append, links_one] at h1
    simp only [links, List.reverse_nil, ok_foldlM_nil] at h2
    obtain ⟨_, _, h1⟩ := h1; subst h2; cases (G.hs h1 hz).1
  | x :: l, [], r, h1, h2 => by
    simp only [List.reverse_cons, links_append, links_one] at h1
    simp only [links, List.reverse_nil, ok_foldlM_nil] at h2
    obtain ⟨_, _, h1⟩ := h1; subst h2; cases (G.hs h1 hz).1
  | x :: l, y :: m, r, h1, h2 => by
    simp only [List.reverse_cons, links_append, links_one] at h1 h2
    obtain ⟨s, h1, h3⟩ := h1; obtain ⟨s', h2, h4⟩ := h2
    have e := (G.hs h3 h4).2
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, e1, e2⟩ := e
    have : x = y := Prod.ext (by revert e1; cases x.1 <;> cases y.1 <;> decide) e2
    rw [this, links_rev G hz h1 h2]
theorem links_eq (G : Good E C) {z r : W} {l m : List Link} (hz : Hs E C .c0 [] z) (h1 : Ok E C (links z l) r) (h2 : Ok E C (links z m) r) : l = m := by
  simpa using links_rev G hz (l := l.reverse) (m := m.reverse) (by simpa using h1) (by simpa using h2)
theorem note_inj (G : Good E C) {o o' : Note} {w : W} (h1 : o.v ≤ MAX) (h2 : o'.v ≤ MAX) (h3 : Ok E C o.cm w) (h4 : Ok E C o'.cm w) : o = o' := by
  have e := (G.hs (ok_h.mp h3) (ok_h.mp h4)).2
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  have e3 := num_max h1 h2 e3
  cases o; cases o'; simp_all
theorem act_open {y : Act} {w : W} (h1 : Ok E C y.rk w) : y.o.v ≤ MAX ∧ ∃ al, Hs E C .rk [al, y.au] w ∧
    ((y.spend = true ∧ ∃ cm, Ok E C y.o.cm cm ∧ Hs E C .sp [y.theta, cm] al) ∨
      (y.spend = false ∧ Hs E C .ou [y.theta, y.o.rcm, y.o.pk, num y.o.v] al)) := by
  simp only [Act.rk, rkIn, rkOut, ok_bind, ok_h, ok_need, ok_ite] at h1
  obtain ⟨_, h0, ⟨hs, cm, h1, al, h3, h4⟩ | ⟨hs, al, h1, h2⟩⟩ := h1
  · exact ⟨h0, al, h4, .inl ⟨hs, cm, h1, h3⟩⟩
  · exact ⟨h0, al, h2, .inr ⟨by simpa using hs, h1⟩⟩
theorem at_eq {o o' : Note} (h1 : o.pk = o'.pk) (h2 : o.v = o'.v) (h3 : o.rcm = o'.rcm) : o = o'.at o.psi := by cases o; cases o'; simp_all [Note.at]
theorem act_inj (G : Good E C) {y y' : Act} {w : W} (h1 : Ok E C y.rk w) (h2 : Ok E C y'.rk w) :
    y.spend = y'.spend ∧ y.o = (if y'.spend then y'.o else y'.o.at y.o.psi) ∧ y.au = y'.au ∧ y.theta = y'.theta := by
  obtain ⟨a1, al, a6, a3⟩ := act_open h1
  obtain ⟨b1, al', b6, b3⟩ := act_open h2
  have e := (G.hs a6 b6).2
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, e0⟩ := e
  rcases a3 with ⟨s, cm, a3, a5⟩ | ⟨s, a5⟩ <;> rcases b3 with ⟨s', cm', b3, b5⟩ | ⟨s', b5⟩ <;> obtain ⟨e1, e⟩ := G.hs a5 b5
  · simp only [List.cons.injEq, and_true] at e
    obtain ⟨e2, rfl⟩ := e
    exact ⟨s.trans s'.symm, by rw [if_pos s']; exact note_inj G a1 b1 a3 b3, e0, e2⟩
  · cases e1
  · cases e1
  · simp only [List.cons.injEq, and_true] at e
    obtain ⟨e2, e3, e4, e5⟩ := e
    exact ⟨s.trans s'.symm, by rw [if_neg (by simp [s'])]; exact at_eq e4 (num_max a1 b1 e5) e3, e0, e2⟩
theorem fcw_open {o : Note} {au w : W} {em fm} (h1 : Ok E C (o.fcw au em fm) w) :
    (em < 2 ^ 64 ∧ fm ≤ o.v) ∧ ∃ r x, Hs E C .fb [o.pk, o.rcm] r ∧ Hs E C .fm [num o.v, r, num em, num fm] x ∧ Hs E C .fcw [x, au] w := by
  simp only [Note.fcw, ok_bind, ok_h, ok_need] at h1; obtain ⟨_, h4, r, h1, x, h2, h3⟩ := h1; exact ⟨h4, r, x, h1, h2, h3⟩
theorem fcw_inj (G : Good E C) {o o' : Note} {au au' w : W} {n n' f f'} (b1 : o.v ≤ MAX) (b2 : o'.v ≤ MAX) (h1 : Ok E C (o.fcw au n f) w)
    (h2 : Ok E C (o'.fcw au' n' f') w) : o = o'.at o.psi ∧ au = au' ∧ n = n' ∧ f = f' := by
  obtain ⟨r1, _, _, a1, a2, a3⟩ := fcw_open h1
  obtain ⟨r2, _, _, c1, c2, c3⟩ := fcw_open h2
  have e := (G.hs a3 c3).2
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  have e := (G.hs a2 c2).2
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨e1, rfl, e2, e3⟩ := e
  have e := (G.hs a1 c1).2
  simp only [List.cons.injEq, and_true] at e
  exact ⟨at_eq e.1 (num_max b1 b2 e1) e.2, rfl, num_inj (by omega) (by omega) e2, num_max (by omega) (by omega) e3⟩
theorem act_au {y : Act} {w : W} (h1 : Ok E C y.rk w) : ∃ x, Hs E C .rk [x, y.au] w := let ⟨_, x, h, _⟩ := act_open h1; ⟨x, h⟩
theorem fcw_au {o : Note} {au w : W} {em fm} (h1 : Ok E C (o.fcw au em fm) w) : ∃ x, Hs E C .fcw [x, au] w := let ⟨_, _, x, _, _, h⟩ := fcw_open h1; ⟨x, h⟩
theorem addr_open {a : Acct} {i : W} {q : W × W × W} (h1 : Ok E C (a.addr i) q) :
    ∃ avk beta, Ok E C a.avk avk ∧ Hs E C .ak [avk, beta] q.1 ∧ Hs E C .pk [q.1, q.2.1] q.2.2 := by
  simp only [Acct.addr, ok_bind, ok_h, ok_pure] at h1
  obtain ⟨avk, h1, beta, _, ak, h2, nk, _, pk, h3, rfl⟩ := h1
  exact ⟨avk, beta, h1, h2, h3⟩
end PrimeDesign.AuthorityProofs
