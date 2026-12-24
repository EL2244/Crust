import WalletProgram.DebtInvariant
/-! Debts through answers and blocks. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {Y : Sync U} {O : Owe E Y} {w v z : World P} {h g : Host P} {a b : Arm N} {d : O.T} {i p k : Nat} {bk : Bool} {co : N.I} {X : Nat → Xs P}
attribute [local irreducible] close feed emit answer
theorem Dh.same {X} (x : Dh O w h a d X) (l : Le w v) (e : v.best = w.best) {F} (t : The (h.arms F).armed a) : Dh O v (h.arms F) a d X := x.to l e rfl t rfl ⟨Nat.le_refl _, x.num.2.2.1⟩ ⟨fun _ => id, rfl, rfl, Nat.le_refl _⟩ fun _ _ => id
theorem Jw.answer {no} (J : Jw O w X) (c : U.word co) (hb : ∀ h ∈ w.hosts, O.Base w h) : Jw O (answer E w k co no) X := by
  have l := answer_le (E := E) (w := w) (k := k) (co := co) (no := no); have e := (answer_eq (E := E) (w := w) (k := k) (co := co) (no := no)).1.2.2.1
  rcases answer_inv (E := E) (w := w) (k := k) (co := co) (no := no) with t | ⟨r, p, r1, r2, r3, t⟩; rwa [t]
  dsimp only at t; generalize LedgerRules.HushGames.answer .. = v at *; generalize hy : Option.filter _ _ = y at t; obtain ⟨t1, t2, t3, t4⟩ := t
  refine J.map l (e ▸ Nat.le_refl _) fun j g m => ?_; simp only [t4, getElem?_map, getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff, Function.comp, Nat.zero_add] at m; obtain ⟨h, m, rfl⟩ := m
  split; exact .inl fun b m => by obtain ⟨_, _, rfl⟩ := mem_map.1 m; rfl
  rename_i n0; refine .inr ⟨h, _, m, rfl, rfl, fun a => by split <;> simp, fun a d k0 bk _ _ t x u => ?_⟩; split; exact .inl nofun
  rename_i n; rw [if_neg n] at t; refine .inr ⟨bk, ?_, u.same l e t⟩; rw [u.arm.1] at n; obtain ⟨z, y', d1, d2, ⟨lb, d3, d4⟩, d5⟩ := x.dev co c; obtain ⟨_, _, ac⟩ := x.act; have py : w.pay (O.id d) = some (O.pay d) := by simp [World.pay, ac]
  have kl := (List.getElem?_eq_some_iff.1 r1).1
  have ox (j' : Nat) (s) (m : v.recs[j']? = some s) (o : s.opn j (O.id d)) : ∃ t, w.recs[j']? = some t ∧ t.opn j (O.id d) := by
    rw [t1, getElem?_set] at m; split at m; rotate_left; exact ⟨s, m, o⟩
    subst j'; cases m; exact ⟨r, r1, o.1, o.2.1, o.2.2.1, .inl (o.2.2.2.resolve_right nofun)⟩
  by_cases ek : k = k0
  · subst ek; obtain ⟨s, s1, s2, s3, s4⟩ := x.r0; cases r1.symm.trans s1; cases r2.symm.trans s2.2.2.2.2.1
    refine ⟨⟨_, (congrArg (·[k]?) t1).trans (getElem?_set_self kl), s2, s3, .inr ⟨y', ?_, d5⟩⟩, fun j s m o => let ⟨t, u, y⟩ := ox j s m o; x.rx j t u y, fun c u => let ⟨z, y, s, t⟩ := x.dev c u; ⟨z, y, l.dev s, t⟩, _, _, l.act' ac⟩
    obtain ⟨q, -, -, wd⟩ := s4.resolve_right (by simp [r3]); have : no = false := by simpa [s3, q, s2.1] using n0
    show some (y.map _) = _; rw [← hy, s2.2.2.2.1, d1, Option.filter_some, if_pos]; rfl
    have d6 : z.lab.any (named E w h.own (O.pay d).src) = true := by rw [d3]; exact d4
    simp only [this, approves, s2.2.2.1, py, d2, d6, Option.any_some, contains_iff_mem.2 wd.1, Bool.and_self, Bool.true_and, BEq.rfl, Bool.not_false, all_eq_true]
    intro t m; have := wd.2 t m; cases e : t.pay <;> simp [e] at this ⊢; by_cases t.yes = true <;> by_cases t.id = O.id d <;> simp_all; omega
  have no (u : useOf y = true) (q : r.id = O.id d) : p ≠ h.own := fun s => by
    simp only [u, q, s, BEq.rfl, Bool.or_true, Bool.and_self, Bool.true_and, Bool.or_eq_true, not_or, bne_iff_ne, Decidable.not_not, Bool.not_eq_true] at n
    exact ek (x.rx k r r1 ⟨q, n.1.2.symm, n.1.1.2, .inr ⟨r3, by simpa using n.2⟩⟩)
  refine x.to l (fun s m _ => by rw [t1, getElem?_set_ne ek, m]) ox fun wd => ⟨?_, fun s m q ys pa => ?_⟩
  · rw [t2]; split; exact mem_filter.2 ⟨wd.1, by simpa using fun a b => no ‹_› b.symm a.symm⟩; exact wd.1
  rw [t3]; rcases mem_or_eq_of_mem_set (t1 ▸ m) with m | rfl; exact wd.2 s m q ys pa
  replace pa := pay_inv pa; obtain ⟨z', j', pa⟩ := pa; obtain ⟨⟨_, _⟩, pb, ⟨⟩⟩ := Option.map_eq_some_iff.1 pa; rw [pb, Option.filter_some] at hy; split at hy <;> subst hy; rotate_left; simp [Rec.yes] at ys
  rename_i ap; simp only [approves, show r.id = _ from q, py, Bool.and_eq_true, Option.any_some, Option.any_eq_true] at ap; obtain ⟨_, -, aq⟩ := ap.2.1.2.2
  exact absurd (O.sole (hb h (mem_of_getElem? ‹w.hosts[j]? = some h›)) aq d4) (no rfl q)
theorem mul_sub_succ (p) {a b} (l : b ≤ a) : p * (a + 1 - b) = p * (a - b) + p := by rw [Nat.succ_sub l, Nat.mul_succ]
theorem Jw.mined {c x} (J : Jw O w fun _ => X0) (cx : Cx U w.chains w.best) (uc : U.ch (x :: c)) (mc : c ∈ w.chains) (hb : ∀ h ∈ w.hosts, O.Base w h) : Jw O (mine E w c x) fun _ => X0 := by
  obtain ⟨⟨e1, e2, e3, e4, e5, -, -, e6, e7⟩, -⟩ := mine_e (E := E) (w := w) (c := c) (b := x); have ub := cx.ch _ cx.best
  have w1 := Y.wt uc ub; have w2 := Y.wt ub uc; simp only [length_cons] at w1 w2; have mt : (mine E w c x).means = w.means ∧ (mine E w c x).told = w.told := by simp only [mine, ring_def, and_self]
  have l : Le w (mine E w c x) := ⟨Nat.le_of_eq e1.symm, e2 ▸ prefix_append .., e4 ▸ fun _ => id, e6 ▸ prefix_rfl, e7 ▸ fun _ r h => ⟨r, h, .refl r⟩⟩
  have dr {j p d k bk} (y : Dr O w j p d k bk) : Dr O (mine E w c x) j p d k bk := y.app l (e7.trans (append_nil _).symm) nofun (mt.1 ▸ id) (mt.2 ▸ Nat.le_refl _)
  have hs := mine_hosts (E := E) (w := w) (c := c) (b := x); generalize mine E w c x = v at *
  refine J.map l (by rw [e3]; split <;> (try simp only [length_cons]) <;> omega) fun j g m => ?_
  rw [hs] at m; replace m := map_inv m; obtain ⟨h, m, rfl⟩ := m; unfold mineH; dsimp only; split
  · exact .inr ⟨h, id, m, rfl, by simp, fun _ => ⟨rfl, .inr rfl⟩, fun _ _ _ bk _ _ t y u => .inr ⟨bk, dr y, u.to l (by rw [e3, if_neg (by omega)]) rfl t rfl ⟨Nat.le_refl _, u.num.2.2.1⟩ ⟨fun _ => id, rfl, rfl, Nat.le_refl _⟩ fun _ _ => id⟩⟩
  split; exact .inl fun b m => by obtain ⟨_, _, rfl⟩ := mem_map.1 m; rfl
  rename_i t; cases cx.uq _ _ (cx.ch c mc) ub (by simpa using t); rw [if_pos (by omega)] at e3
  refine .inr ⟨h, _, m, rfl, rfl, fun a => by split <;> simp, fun a d k bk gr _ t y u => ?_⟩; generalize hg : Host.mk .. = g at t ⊢; split; exact .inl nofun
  rename_i n; rw [if_neg n] at t; have gs : g.st = h.st ∧ g.upto = h.upto ∧ g.ln = h.ln ∧ g.on = h.on ∧ g.shown = h.shown ∧ g.beat = h.beat ∧ g.passes = 0 := hg ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_cases ex : O.e d < v.best.length + N.life / 5 ∨ ¬g.kn v.best.length; exact .inl fun e q => by cases u.arm.2.1.symm.trans q; exact .inr (.inr ex)
  obtain ⟨x1, x2⟩ := not_or.1 ex; obtain ⟨φ, c, p1, p2, p3, p4, p5, p6⟩ := u.ph; have nm := u.num; have pl := p3.length_le; rw [e3, length_cons] at x1
  have kk : N.pace * (w.best.length + 1 - (a.t0 + (decide (h.passes < N.pace)).toNat)) ≤ N.pace * (w.best.length - a.t0) + min h.passes N.pace ∧ a.t0 + (decide (h.passes < N.pace)).toNat ≤ w.best.length + 1 := by
    by_cases q : h.passes < N.pace <;> simp only [q, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, Nat.add_sub_add_right, Nat.add_zero, mul_sub_succ _ nm.2.2.1] <;> omega
  refine .inr ⟨bk, dr y, t, u.arm, ⟨gs.2.2.1 ▸ u.hst.1, gs.2.2.2.1 ▸ u.hst.2.1, gs.2.2.2.2.1 ▸ u.hst.2.2.1, Classical.not_not.1 x2⟩, by rw [e3, gs.2.2.2.2.2.2]; simp only [length_cons]; omega, gs.1 ▸ gs.2.2.2.2.2.1 ▸ u.sn, fun s q o => ?_,
    φ, c, gs.1 ▸ O.mono l.now l.sig' p1, gs.1 ▸ p2, e3 ▸ p3.trans (suffix_cons ..), p4, fun q => ?_, p6⟩
  · rcases suffix_cons_iff.1 (e3 ▸ q) with rfl | q; rotate_left; exact u.due s q o
    simp only [Bool.or_eq_true, not_or, bne_iff_ne, Decidable.not_not, any_eq_true, not_exists, not_and, mem_flatMap, u.arm.2.2.1, u.arm.1, Option.bind_some, Option.any_eq_true, forall_exists_index, and_imp, contains_iff_mem] at n
    refine O.grow (hb h (mem_of_getElem? m)) gr p1 (u.due _ suffix_rfl (by omega)) uc (by omega) n.1 (contains_iff_mem.2 u.hst.1) fun k q t o => ⟨?_, fun a b i c v e => (n.2 t k q o).2 a b v e i c⟩
    obtain ⟨y, s1, s2⟩ := all_eq_false.1 (Bool.not_eq_true _ ▸ (n.2 t k q o).1); simp only [Bool.or_eq_true, not_or, bne_iff_ne, beq_iff_eq, Decidable.not_not] at s2; exact ⟨y, s1, s2.1⟩
  · have := p5 (by omega); unfold Tm at this ⊢; rw [e3, gs.2.2.2.2.2.1, gs.2.2.2.2.2.2]; refine ⟨Nat.le_trans ?_ this.1, this.2⟩; cases φ <;> simp only [cost, length_cons] <;> try omega
    rename_i n r; by_cases q : w.best.length + 1 ≤ n; have := mul_sub_succ N.pace q; rw [Nat.add_sub_add_right] at this; omega; rw [Nat.sub_eq_zero_of_le (show n ≤ _ + 1 by omega)]; omega
end LedgerRules.HushGames
