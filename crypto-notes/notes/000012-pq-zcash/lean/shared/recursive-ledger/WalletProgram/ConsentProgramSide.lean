import WalletProgram.KeysGame
/-! CONSENT, program side. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI LawL)
section
variable {E : Env} {c : Ctx E} {s : State E}
def Out.np : Out E → Prop | .planned .. => False | _ => True
def Out.nj : Out E → Prop | .pack .. | .job .. => False | _ => True
theorem poll_n {q} : ∀ o ∈ (poll c s q).2, o.np ∧ o.nj := by
  unfold poll; split; simp; dsimp only; generalize take .. = l; split; simp [Out.np, Out.nj]; intro o u; obtain ⟨_, -, rfl⟩ := mem_map.1 u; exact ⟨trivial, trivial⟩
theorem go_np {k q} : ∀ o ∈ (go c s k q).2, o.np := by
  unfold go; dsimp only; split; rotate_left; exact fun o u => (poll_n o u).1
  generalize State.mk .. = t; unfold form arm; dsimp only; repeat' split
  all_goals simp [Out.np]
theorem pay_nj {k x} : ∀ o ∈ (pay c s k x).2, o.nj := by
  unfold pay; dsimp only; repeat' split
  all_goals first | exact one trivial | exact fun o u => (mem_append.1 u).elim (by simp only [mem_cons, not_mem_nil, or_false]; rintro (rfl | rfl) <;> trivial) fun u => (poll_n o u).2
theorem word_out {u} (h : (∃ x, u = .pay x) ∨ ∃ j, u = .go .redo j) : (∀ o ∈ (user c s u).2, o.np) ∨ ∀ o ∈ (user c s u).2, o.nj := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> unfold user <;> dsimp only <;> repeat' split
  all_goals first | exact .inl (one trivial) | contradiction | exact elim_ (p := fun r : R E => (∀ o ∈ r.2, o.np) ∨ ∀ o ∈ r.2, o.nj) (.inr pay_nj) (fun _ => .inl go_np) | exact elim_ (p := fun r : R E => (∀ o ∈ r.2, o.np) ∨ ∀ o ∈ r.2, o.nj) (.inl nof) fun _ => .inr pay_nj
theorem drop_pend {r} : (∀ o ∈ (step c s (.user (.drop r))).2, ∃ t, o = .timer t) ∧ ∀ q ∈ (step c s (.user (.drop r))).1.pend, q.stop = true ∨ q.rid ≠ r ∧ ∃ y ∈ s.pend, y.id = q.id ∧ y.stop = q.stop := by
  refine ⟨fun o u => (step_out u).resolve_left nofun, fun q u => ?_⟩
  have u : q ∈ (act c (wk c s) (.user (.drop r))).1.pend := by have : q ∈ ((act c (wk c s) _).then _).1.pend := u; unfold R.then at this; dsimp only at this; split at this <;> exact this
  have o (y) (v : y ∈ (wk c s).pend) : ∃ t ∈ s.pend, t.id = y.id ∧ t.stop = y.stop := by
    unfold wk at v; split at v; rotate_left; exact ⟨y, v, rfl, rfl⟩; obtain ⟨t, v', rfl⟩ := mem_map.1 v; exact ⟨t, v', by unfold shut; split <;> exact ⟨rfl, rfl⟩⟩
  simp only [act, user] at u; cases f : (wk c s).file r <;> rw [f] at u
  · exact .inr ⟨by simpa using find?_eq_none.1 f q u, o q u⟩
  · obtain ⟨y, v, rfl⟩ := mem_map.1 u; split; exact .inl rfl; exact .inr ⟨(file_inv f).2 ▸ ‹_›, o y v⟩
end
variable {N : Net} {E : Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} {g : Cfg N} {h : Host L g} {now co}
theorem drop_done {i} : ∀ q ∈ (h.step now co (.drop i)).s.pend, q.aid = L.aid i → q.stop = true := by
  have : ∀ (l : List E.Q) (b : Host L g), (∀ q ∈ b.s.pend, q.aid = L.aid i → q.stop = true ∨ q.rid ∈ l.map (·.rid)) → ∀ q ∈ (l.foldl (fun h q => h.run now co (L.ora · [] [] []) (.user (.drop q.rid))) b).s.pend, q.aid = L.aid i → q.stop = true := fun l => by
    induction l with
    | nil => exact fun _ a q u v => (a q u v).resolve_right nofun
    | cons t l ih =>
      refine fun b a => ih _ fun q u v => ?_; have d := drop_pend (c := cx b now co (L.ora · [] [] [])) (s := b.s) (r := t.rid)
      have e : (b.run now co (L.ora · [] [] []) (.user (.drop t.rid))).s = (step (cx b now co (L.ora · [] [] [])) b.s (.user (.drop t.rid))).1 := by unfold Host.run; exact fold_ind (Q := fun x : Host L g => x.s = (step _ b.s (.user (.drop t.rid))).1) (fun _ o m p => by obtain ⟨_, rfl⟩ := d.1 o m; exact p) rfl
      rcases d.2 q (e ▸ u) with z | ⟨n, y, y1, y2, y3⟩; exact .inl z
      exact (a y y1 ((congrArg (·.2.1) y2).trans v)).imp y3.symm.trans fun z => (mem_cons.1 ((show y.rid = q.rid from congrArg (·.1) y2) ▸ z)).resolve_left n
  exact this _ h fun q u v => .inr (mem_map_of_mem (mem_filter.2 ⟨u, decide_eq_true v⟩))
def prG (l : List (GOut L)) : List (E.I × Nat) := l.filterMap fun | .ask m _ (_, .press j _) => some (j, m) | _ => none
def shG (l : List (GOut L)) : List Nat := l.filterMap fun | .ask m _ (_, .shw ..) => some m | _ => none
theorem emits_asks {a} : ∀ (os : List _) (h : Host L g), ∃ l, (os.foldl (Host.emit · now co a) h).out = h.out ++ l ∧ prG l <+ prs (E := L.env g) os ∧ shG l <+ shs os
  | [], _ => ⟨[], by simp, .slnil, .slnil⟩
  | o :: os, h => by
    obtain ⟨l, p, q, r⟩ := emits_asks (a := a) os (h.emit now co a o)
    suffices ∃ t, (h.emit now co a o).out = h.out ++ t ∧ prG t <+ prs (E := L.env g) [o] ∧ shG t <+ shs [o] by
      obtain ⟨t, x, y, z⟩ := this; refine ⟨t ++ l, by rw [foldl_cons, p, x, append_assoc], ?_, ?_⟩
      · have := y.append q; simp only [prG, prs, ← filterMap_append] at this; exact this
      · have := z.append r; simp only [shG, shs, ← filterMap_append] at this; exact this
    have n {t : List (GOut L)} {a b} (x : ∀ y ∈ t, prG [y] = [] ∧ shG [y] = []) : prG t <+ a ∧ shG t <+ b := by
      rw [show prG t = [] from filterMap_eq_nil_iff.2 fun y u => filterMap_eq_nil_iff.1 (x y u).1 y mem_cons_self, show shG t = [] from filterMap_eq_nil_iff.2 fun y u => filterMap_eq_nil_iff.1 (x y u).2 y mem_cons_self]; simp
    unfold Host.emit; repeat' split
    all_goals first | exact ⟨[], (append_nil _).symm, n nof⟩ | exact ⟨_, rfl, n (one ⟨rfl, rfl⟩)⟩ | exact ⟨_, rfl, .refl _, .refl _⟩ | exact ⟨_, rfl, n (forall_mem_map.2 fun _ _ => ⟨rfl, rfl⟩)⟩ | refine ⟨_, rfl, ?_⟩
    · cases h.s.file _; exact n nof; exact ⟨.refl _, .refl _⟩
    · exact n fun y u => by simp only [Option.mem_toList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at u; obtain ⟨_, -, _, -, rfl⟩ := u; exact ⟨rfl, rfl⟩
abbrev Arms (N : Net) := List (Nat × Option N.I × Bool × List Nat)
variable (L) in
abbrev idp (p : E.I × E.I × E.P) : Nat := L.unaid p.2.1
variable (L) in
abbrev txp (p : E.I × E.I × E.P) : N.I := L.up (E.txid p.2.2)
/-- τ: the one file and txid of each act; I: armed acts -/
def Item (w : World L.prog) (τ : Nat → E.I × N.I) (I : Nat → Prop) (A : Arms N) : GOut L → Prop
  | .ask m i (_, .press j x) => I i ∧ τ i = (j, L.about x) ∧ (∃ y a b c, w.acts[i]? = some (.pay y a b c)) ∧ ∀ r ∈ A, r.1 = i → m ∉ r.2.2.2
  | .ask m i (_, .shw ..) => I i ∧ (∃ a j, w.acts[i]? = some (.addr a j)) ∧ ∀ r ∈ A, r.1 = i → m ∉ r.2.2.2
  | .send _ f => ∃ i, I i ∧ (τ i).2 = N.txid (N.tx f) ∧ w.asked i (τ i).2 = true
  | .job d x => ∃ i, I i ∧ (τ i).2 = L.up x.2.2 ∧ w.asked i (τ i).2 = true ∧ ∃ y a b, w.acts[i]? = some (.pay y a b (some d))
  | _ => True
theorem Item.mono {w v : World L.prog} {τ τ' I I' A A' y} (x : Le w v) (a : ∀ i, I i → I' i ∧ τ' i = τ i) (b : ∀ m i q, y = .ask m i q → ¬q.2.key → (∀ r ∈ A, r.1 = i → m ∉ r.2.2.2) → ∀ r ∈ A', r.1 = i → m ∉ r.2.2.2) (h : Item w τ I A y) : Item v τ' I' A' y := by
  unfold Item at h ⊢; split at h
  · obtain ⟨p, q, ⟨_, _, _, _, r⟩, s⟩ := h; exact ⟨(a _ p).1, (a _ p).2.trans q, ⟨_, _, _, _, x.act r⟩, b _ _ _ rfl id s⟩
  · obtain ⟨p, ⟨_, _, r⟩, s⟩ := h; exact ⟨(a _ p).1, ⟨_, _, x.act r⟩, b _ _ _ rfl id s⟩
  · obtain ⟨i, p, q, r⟩ := h; exact ⟨i, (a _ p).1, (a _ p).2 ▸ q, (a _ p).2 ▸ x.asked r⟩
  · obtain ⟨i, p, q, r, _, _, _, s⟩ := h; exact ⟨i, (a _ p).1, (a _ p).2 ▸ q, (a _ p).2 ▸ x.asked r, _, _, _, x.act s⟩
  · trivial
def FA (w : World L.prog) (f : L.File) : Prop := ∀ q ∈ f.2.2.2.1, w.asked (idp L q.id) (txp L q.id) = true
/-- D: an act that is being dropped; C: what is known of a file whose first request is still out -/
structure Core (w : World L.prog) (A : Arms N) (last : Nat) (t : Host L g) (V : List E.I) (l : List (GOut L)) (τ : Nat → E.I × N.I) (I D : Nat → Prop) (C : E.I → Prop) : Prop where
  fs : ∀ f ∈ t.fs, FA w f
  ask : ∀ p ∈ t.s.sig.pl, w.asked (idp L p) (txp L p) = true ∨ C p.2.1 ∧ ∃ m x, .ask m (idp L p) (g.grp, .press p.1 x) ∈ l ∧ L.about x = txp L p
  a1 : ∀ r ∈ A, ∀ x ∈ r.2.1, x = (τ r.1).2
  act : 1000 * last ≤ t.s.seen + E.gap → ∀ p, Act t.s.sig V p → D (idp L p) ∨ idp L p ∈ A.map (·.1) ∧ τ (idp L p) = (p.1, txp L p) ∧
    ∀ m, (∃ r ∈ A, r.1 = idp L p ∧ m ∈ r.2.2.2) ∨ (p.1, m) ∈ prG l → (p.1, m) ∈ t.s.tried
  item : ∀ y ∈ l, Item w τ I A y
  nd : (prG l).Nodup ∧ (shG l).length ≤ 1
theorem Core.le {w v : World L.prog} {A last V l τ I D C} (x : Le w v) (a : Core w A last h V l τ I D C) : Core v A last h V l τ I D C :=
  ⟨fun f u q m => x.asked (a.fs f u q m), fun p u => (a.ask p u).imp_left x.asked, a.a1, a.act, fun y u => (a.item y u).mono x (fun _ p => ⟨p, rfl⟩) fun _ _ _ _ _ => id, a.nd⟩
theorem dull_n {l : List (GOut L)} (d : ∀ y ∈ l, Dull y) : prG l = [] ∧ shG l = [] ∧ ∀ {w τ I A}, ∀ y ∈ l, Item w τ I A y :=
  ⟨filterMap_eq_nil_iff.2 fun y u => by have := d y u; cases y <;> first | rfl | exact this.elim, filterMap_eq_nil_iff.2 fun y u => by have := d y u; cases y <;> first | rfl | exact this.elim,
    fun y u => by have := d y u; cases y <;> first | trivial | exact this.elim⟩
theorem mem_prG {l : List (GOut L)} {j m} : (j, m) ∈ prG l ↔ ∃ i r x, .ask m i (r, .press j x) ∈ l := mem_filterMap.trans ⟨fun ⟨o, a, b⟩ => by split at b <;> cases b; exact ⟨_, _, _, a⟩, fun ⟨_, _, _, a⟩ => ⟨_, a, rfl⟩⟩
end LedgerRules.ConsentProgram
