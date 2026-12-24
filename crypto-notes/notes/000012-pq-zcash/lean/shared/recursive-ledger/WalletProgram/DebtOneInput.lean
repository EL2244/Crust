import WalletProgram.DebtAnswersBlocks
/-! Debts through one input. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {Y : Sync U} {O : Owe E Y} {κ} {w v z : World P} {h g : Host P} {a b : Arm N} {d : O.T} {i p k n : Nat} {bk : Bool} {co : N.I} {X X' : Nat → Xs P}
attribute [local irreducible] close feed emit answer
theorem The.filter {l id} (t : The l a) (n : a.id ≠ id) : The (l.filter (·.id != id)) a := ⟨mem_filter.2 ⟨t.1, by simpa using n⟩, fun b m => t.2 b (mem_filter.1 m).1⟩
theorem book_arm {x} : (book E w co h x).ln.know = h.ln.know ∧ ∀ id, (∃ y ag hd, x = .act id y ag hd ∧ The (book E w co h x).armed ⟨id, none, ag, co, debt E w h id y ag, w.best.length, 0, []⟩) ∨
    (∀ y ag hd, x = .act id y ag hd → ∃ s, y = .serv s) ∧ (∀ b ∈ (book E w co h x).armed, b.id = id → ∃ a ∈ h.armed, b.id = a.id ∧ (b.owe = none ∨ b.owe = a.owe)) ∧
      ∀ a, The h.armed a → a.id = id → (∀ b ∈ (book E w co h x).armed, b.id = id → b.owe = none) ∨ The (book E w co h x).armed a ∧ x ≠ .drop id := by
  have ac {j y ag hd} (e : x = .act j y ag hd) (t : (book E w co h x).armed = ⟨j, none, ag, co, debt E w h j y ag, w.best.length, 0, []⟩ :: h.armed.filter (·.id != j)) (id) : (∃ y ag hd, x = .act id y ag hd ∧ The (book E w co h x).armed ⟨id, none, ag, co, debt E w h id y ag, w.best.length, 0, []⟩) ∨
    (∀ y ag hd, x = .act id y ag hd → ∃ s, y = .serv s) ∧ (∀ b ∈ (book E w co h x).armed, b.id = id → ∃ a ∈ h.armed, b.id = a.id ∧ (b.owe = none ∨ b.owe = a.owe)) ∧
      ∀ a, The h.armed a → a.id = id → (∀ b ∈ (book E w co h x).armed, b.id = id → b.owe = none) ∨ The (book E w co h x).armed a ∧ x ≠ .drop id := by
    rw [t]; subst e; by_cases q : j = id
    · subst q; exact .inl ⟨_, _, _, rfl, mem_cons_self, fun b m u => (mem_cons.1 m).resolve_right fun m => by simpa [u] using (mem_filter.1 m).2⟩
    · exact .inr ⟨fun _ _ _ e => by cases e; exact absurd rfl q, fun b m u => ⟨b, (mem_filter.1 ((mem_cons.1 m).resolve_left (by rintro rfl; exact q u))).1, rfl, .inr rfl⟩, fun a s u => have := s.filter (id := j) (by omega)
        .inr ⟨⟨mem_cons_of_mem _ this.1, fun b m y => (mem_cons.1 m).elim (by rintro rfl; exact absurd (y.trans u) q) (this.2 b · y)⟩, nofun⟩⟩
  rcases x with ⟨_, _ | _ | _, _, _⟩ | j | _ | _ | _ | _ | _
  iterate 2 exact ⟨rfl, ac rfl rfl⟩
  · exact ⟨rfl, fun _ => .inr ⟨fun _ _ _ e => by cases e; exact ⟨_, rfl⟩, fun b m _ => ⟨b, m, rfl, .inr rfl⟩, fun _ t _ => .inr ⟨t, nofun⟩⟩⟩
  · refine ⟨rfl, fun id => .inr ⟨nofun, fun b m _ => ⟨b, (mem_filter.1 m).1, rfl, .inr rfl⟩, fun a t u => ?_⟩⟩; by_cases q : j = id
    exact .inl fun b m y => by simpa [y, q] using (mem_filter.1 m).2
    exact .inr ⟨t.filter (by omega), fun e => by cases e; exact q rfl⟩
  rotate_left 2
  · refine ⟨rfl, fun id => .inr ⟨nofun, fun b m _ => ?_, fun a t u => ?_⟩⟩; obtain ⟨a, m', rfl⟩ := mem_map.1 m; exact ⟨a, m', by split <;> simp⟩
    unfold book Host.arms; dsimp only; generalize map _ (filter _ h.ln.know) = l; have := t.map (f := fun a => if l.contains a.id then { a with owe := none } else a) fun _ => by split <;> rfl
    by_cases q : l.contains a.id = true <;> simp only [q] at this; exact .inl fun b m y => by rw [this.2 b m (y.trans u.symm)]; rfl
    exact .inr ⟨this, nofun⟩
  all_goals exact ⟨rfl, fun _ => .inr ⟨nofun, fun b m _ => ⟨b, m, rfl, .inr rfl⟩, fun _ t _ => .inr ⟨t, nofun⟩⟩⟩
theorem feed_split {x} (a : w.hosts[i]? = some h) : ∃ hs al g sn fl F, let y := P.step h.st w.now co x; let t := P.tip y.1
    feed E i co w x = { y.2.foldl (emit E i co) { w with hosts := hs, alarm := al } with snaps := sn, files := fl } ∧ hs[i]? = some g ∧ (g.st = y.1 ∧ g.own = h.own ∧ g.grp = h.grp ∧ g.on = h.on ∧ g.upto = h.upto ∧ g.shown = h.shown ∧ g.ln.know = h.ln.know) ∧
    g.armed = (book E w co (slp w h) x).armed.map F ∧ (F = ({ · with owe := none }) ∧ t ≠ P.tip h.st ∨ F = id ∧ (t = P.tip h.st ∨ (w.chain t).all fun c => under c w.best || (h.shown.bind (w.chain ·.1)).all (weight c ≤ weight ·))) := by
  have e := book_eq (E := E) (w := w) (co := co) (x := x) (h := slp w h); have k := (book_arm (E := E) (w := w) (co := co) (x := x) (h := slp w h)).1
  have s : (slp w h).sm = h.sm ∧ (slp w h).on = h.on ∧ (slp w h).ln.know = h.ln.know := by unfold slp; split <;> exact ⟨rfl, rfl, rfl⟩
  rw [feed_def a]; generalize book .. = b at *; simp only [Host.lv, Host.sm, Prod.mk.injEq] at e s; dsimp only; rw [e.1.2.1, s.1.1]; generalize P.step .. = y
  obtain ⟨lo, pb, sd, al, -, c⟩ := close_def (E := E) (w := w) (i := i) (co := co) (h := { b with st := y.1 }) (old := P.tip h.st) (tok := tokL x) (os := y.2); rw [c]
  have q := pre_eq (w := w) (π := fun g => (g.st, g.own, g.grp, g.on, g.upto, g.shown, g.ln.know)) (h := { b with st := y.1 }) (old := P.tip h.st) (l := lo); simp only [Prod.mk.injEq] at q
  have r : (pre1 w { b with st := y.1 } lo).armed = b.armed := rfl
  suffices ∃ F, _ ∧ _ from let ⟨F, t⟩ := this; ⟨_, al, _, _, _, F, rfl, getElem?_set_self (List.getElem?_eq_some_iff.1 a).1, by dsimp only; simp only [q]; simp only [e, s, k, and_self], t⟩
  unfold pre2; dsimp only; rw [← s.1.2.2.2.2.2.2, ← e.2.2]; split <;> rename_i t
  exact ⟨id, by simp [r], .inr ⟨rfl, by simpa only [Bool.or_eq_true, beq_iff_eq] using t⟩⟩; exact ⟨_, congrArg (map _) r, .inl ⟨rfl, fun u => t (by simp [u])⟩⟩
theorem debt_inv {id x ln lg u ag e} (m : debt E w h id (.pay x ln lg u) ag = some e) : h.ready E w = true ∧ e ≤ w.best.length + N.life := by
  unfold debt at m; dsimp only at m; repeat' split at m
  all_goals first | cases m; exact ⟨‹_›, by omega⟩ | cases m
theorem ready_inv (r : h.ready E w = true) (e : h.grp = none) : (∃ s ∈ h.shown, s.2.1 = w.now ∧ s.1 = tipOf w.best) ∧ 0 ∈ h.on := by
  simp only [Host.ready, Host.able, Host.g, e, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at r; obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, o⟩, -⟩, -⟩, -⟩, -⟩, s, s1, s2⟩, _, s3, s4⟩, -⟩ := r; cases s1.symm.trans s3; exact ⟨⟨s, s1, s2, s4⟩, by simpa using o⟩
theorem Pot.now (p : Pot Y κ w h n) (cx : Cx U w.chains w.best) (r : ∃ s ∈ h.shown, s.2.1 = w.now ∧ s.1 = tipOf w.best) : Y.Lit h.st w.best ∧ Y.On h.st w.now := by
  obtain ⟨s, s1, s2, s4⟩ := r; obtain ⟨-, -, c, c1, c2, d, d1, d2, d3⟩ := p.sh s s1; cases cx.uq _ _ (cx.ch c c1) (cx.ch _ cx.best) (c2.trans s4)
  obtain ⟨rfl, y⟩ := d3.resolve_left (Nat.not_lt.2 (cx.long d d1)); exact ⟨d2, y s2⟩
theorem lim_pos (Y : Sync U) (t) : N.pace < N.pace * (lim P t + 1) := by
  have := Y.par; have : 2 ≤ lim P t + 1 := by unfold lim; split <;> omega
  have := Nat.mul_le_mul_left N.pace this; omega
theorem cost_new {L p bt t l} (a : t ≤ bt + 7) (b : l ≤ L) (φ : Phs) : cost N L p bt φ ≤ p + φ.new N t l ∧ p + φ.res ≤ cost N L p bt φ := by
  cases φ <;> simp only [cost, Phs.new, Phs.res]; omega; rotate_left; omega
  rename_i n _; have := Nat.mul_le_mul_left N.pace (show n - L ≤ n - l by omega); omega
theorem tm_top {L φ t l} (e : a.t0 = L) (c : φ.new N t l ≤ N.pace * lim P a.top) (b : l ≤ L) (y : h.beat ≤ t) (u : ∀ u r, φ = .due u r → 1000 * t ≤ u) (x : t ≤ h.beat + 7) : Tm L h a φ :=
  ⟨by have := (cost_new (N := N) (p := min h.passes N.pace) x b φ).1; rw [e, Nat.sub_self, Nat.mul_add]; omega, fun s r e => by have := u s r e; omega⟩
theorem Iw.stp {Z x} (f : E.wf = true) (q : U.Uq) (kf : Kf Y κ z) (I : Iw E Y κ w Z) (m : Mid U E z w) (l : Le (LedgerRules.HushGames.feed E i co w x) z) (hd : ∀ s hs pf y, x = .net s hs pf y → heardOk w hs pf = true) (a : w.hosts[i]? = some h) (e : h.ln.edit = false) :
    ∃ g n k, Fed i co x w (LedgerRules.HushGames.feed E i co w x) h g ∧ Heard U w.chains x ∧ Bs E Y w h ∧ Un w h ∧ Pot Y κ w h n ∧ Pot Y κ (LedgerRules.HushGames.feed E i co w x) g k ∧ Stp Y w x h g n k := by
  obtain ⟨g, d⟩ := feed_fed (E := E) (co := co) (x := x) a
  obtain ⟨k, p, n, y⟩ := ((I.feed (X' := fun j g k => ∃ n, j = i → Heard U w.chains x ∧ Bs E Y w h ∧ Un w h ∧ Pot Y κ w h n ∧ Stp Y w x h g n k) f q kf m l hd (fun _ e _ _ _ => ⟨0, (absurd · e)⟩)
    fun _ _ n _ t _ u1 u2 u3 u4 _ u5 _ => by cases a.symm.trans t; exact ⟨n, fun _ => ⟨u1, u2, u3, u4, u5⟩⟩).hosts i g d.new).2.2 (d.ln.1.trans e)
  obtain ⟨u1, u2, u3, u4, u5⟩ := y rfl; exact ⟨g, n, k, d, u1, u2, u3, u4, p, u5⟩
end LedgerRules.HushGames
