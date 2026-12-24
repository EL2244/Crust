import Vrf.Hash.Clock.Proof.Sound
/-! The game on drawn values y and drawn digests D. Its state holds no secret. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Function Shape
variable {s : Shape} {Msg : Type}

section Choose
variable {row row' : Fin s.m → Fin s.tries → Node} {l : List (Fin s.m)}
theorem choose_congr (h : ∀ o ∈ (choose row l).2.2, row' o = row o) : choose row' l = choose row l := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    simp only [choose] at h ⊢
    cases e : pick (row o) <;> simp only [e, Option.elim] at h ⊢ <;> rw [h o (by simp), e]
    simp only [ih fun o' i => h o' (by simp [i])]
theorem choose_some {r} (h : (choose row l).1 = some r) : r.1 ∈ (choose row l).2.2 ∧ pick (row r.1) = some r.2 := by
  induction l with
  | nil => cases h
  | cons o l ih =>
    simp only [choose] at h ⊢
    cases e : pick (row o) <;> simp only [e, Option.elim] at h ⊢
    · exact ⟨by simp [(ih h).1], (ih h).2⟩
    · cases h; exact ⟨by simp, e⟩
theorem choose_tried {o} (h : o ∈ (choose row l).2.2) (p : (pick (row o)).isSome) : (choose row l).1.isSome := by
  induction l with
  | nil => cases h
  | cons o' l ih =>
    simp only [choose] at h ⊢
    cases e : pick (row o') <;> simp only [e, Option.elim] at h ⊢
    · rcases List.mem_cons.1 h with rfl | h
      · simp [e] at p
      · exact ih h
    · rfl
theorem choose_split : (choose row l).2.2 ++ (choose row l).2.1 = l := by
  induction l with
  | nil => rfl
  | cons o l ih => simp only [choose]; cases pick (row o) <;> simp [ih]
end Choose

variable (s Msg)
abbrev Ix := Fin s.w × Msg
abbrev Rows := s.Key → Ix s Msg → Fin s.tries → Node
abbrev Forged := ℕ × Msg × Sig s
/-- mark gives the position of the clock and the message on which a key was tried. -/
structure Abs where
  (now : ℕ) (rest : List (Fin s.m)) (mark : s.Key → Option (Ix s Msg)) (signed : List (ℕ × Msg)) (stolen : Prop)
  (last : Option (Forged s Msg))
inductive Say | key | sign (m : Msg) | tick | steal | finish (f : Forged s Msg)
variable {s Msg}
abbrev Say.Reply : Say s Msg → Type
  | .key => s.Roots | .sign _ => Option (Sig s) | .tick => Unit | .steal => State s | .finish _ => Unit
namespace Abs
variable (y : Name s → Node) (D : Rows s Msg) (u : Abs s Msg)
def start : Abs s Msg := ⟨0, List.finRange _, fun _ => none, [], False, none⟩
abbrev key (o : Fin s.m) : s.Key := s.key (u.now / s.w) o
def ix (m : Msg) (k : s.Key) : Ix s Msg := (u.mark k).getD (.ofNat _ u.now, m)
def tick : Abs s Msg := { u with now := u.now + 1, rest := later s u.now u.rest }
def tries (m : Msg) := choose (fun o => D (u.key o) (u.ix m (u.key o))) u.rest
def spent (m : Msg) : Abs s Msg := { u with
  rest := (u.tries D m).2.1, mark := fun k => if ∃ o ∈ (u.tries D m).2.2, k = u.key o then some (u.ix m k) else u.mark k }
def sign (m : Msg) : Abs s Msg :=
  if (u.tries D m).1.isSome then { (u.spent D m).tick with signed := (u.now, m) :: u.signed } else u.spent D m
abbrev Shut : Prop := u.stolen ∨ s.N ≤ u.now
def step : Say s Msg → Abs s Msg
  | .key => u
  | .sign m => if u.Shut then u else u.sign D m
  | .tick => if u.Shut then u else u.tick
  | .steal => { u with stolen := True }
  | .finish f => { u with last := some f }
def reply : (x : Say s Msg) → x.Reply
  | .key => roots y
  | .sign m => if u.Shut then none else (u.tries D m).1.map fun r => sig y (u.key r.1) (u.ix m (u.key r.1)).1 r.2
  | .steal => conc y u.now u.rest
  | .tick | .finish _ => ()
def send (x : Say s Msg) (u : Abs s Msg) : x.Reply × Abs s Msg := (u.reply y D x, u.step D x)
/-- The key is unspent, and its run has not ended. -/
def Live (k : s.Key) : Prop := u.now / s.w < k / s.m ∨ ∃ o ∈ u.rest, k = u.key o
structure Inv : Prop where
  nodup : u.rest.Nodup
  ended : s.N ≤ u.now → u.rest = []
  fresh : ∀ k, u.Live k → u.mark k = none
  logged : ∀ k i, u.mark k = some i → (pick (D k i)).isSome → (k / s.m * s.w + i.1, i.2) ∈ u.signed
variable {y D u}
theorem sign_mark (m) : (u.sign D m).mark = (u.spent D m).mark := by unfold sign; split_ifs <;> rfl
theorem sign_stolen (m) : (u.sign D m).stolen = u.stolen := by unfold sign; split_ifs <;> rfl
theorem mark_keep {x k i} (h : u.mark k = some i) : (u.step D x).mark k = some i := by
  cases x <;> simp only [step] <;> (try split_ifs) <;> try exact h
  simp only [sign_mark, spent, ix, h]; simp
theorem mark_new {x k} (h : u.mark k = none) : (u.step D x).mark k = none ∨
    ∃ m, x = .sign m ∧ (u.step D x).mark k = some (.ofNat _ u.now, m) := by
  cases x <;> simp only [step] <;> (try split_ifs) <;> try exact .inl h
  simp only [sign_mark, spent, ix, h]; split_ifs <;> simp
theorem live_tick {k} (h : u.tick.Live k) : u.Live k := by
  have := Nat.div_le_div_right (c := s.w) (show u.now ≤ u.now + 1 by omega)
  obtain h | ⟨o, i, rfl⟩ := h
  · exact .inl (this.trans_lt h)
  · simp only [tick, later] at i
    split_ifs at i with l' b
    · cases i
    · exact .inl (by rw [show (u.tick.key o : ℕ) / s.m = _ from key_run (slot_run (not_le.1 l')) o]; exact (Nat.succ_div_of_mod_eq_zero b).ge)
    · exact .inr ⟨o, i, congrArg (s.key · o) (Nat.succ_div_of_mod_ne_zero b)⟩
theorem Inv.tick (h : u.Inv D) : u.tick.Inv D :=
  ⟨by simp only [Abs.tick, later]; split_ifs; exacts [.nil, List.nodup_finRange _, h.nodup], fun e => if_pos e,
    fun k a => h.fresh k (live_tick a), h.logged⟩
theorem Inv.ix (h : u.Inv D) (m) {o} (i : o ∈ u.rest) : u.ix m (u.key o) = (.ofNat _ u.now, m) := by
  rw [Abs.ix, h.fresh _ (.inr ⟨o, i, rfl⟩)]; rfl
theorem Inv.sign (h : u.Inv D) (l : u.now < s.N) (m) : (u.sign D m).Inv D := by
  have sp : (u.tries D m).2.2 ++ (u.tries D m).2.1 = u.rest := choose_split
  have nd := List.nodup_append.1 (sp ▸ h.nodup)
  have r := slot_run l
  have fr : ∀ k, (u.spent D m).Live k → (u.spent D m).mark k = none := fun k a => by
    refine (if_neg ?_).trans (h.fresh k (a.imp_right fun ⟨o, i, e⟩ => ⟨o, sp ▸ List.mem_append_right _ i, e⟩))
    rintro ⟨o, i, rfl⟩
    obtain a | ⟨o', i', e⟩ := a
    · exact absurd a (by rw [key_run r]; exact lt_irrefl _)
    · exact nd.2.2 o i o' i' ((key_o r o).symm.trans ((congrArg (fun k : s.Key => Fin.ofNat s.m k) e).trans (key_o r o')))
  have lg : ∀ k i, (u.spent D m).mark k = some i → (pick (D k i)).isSome → (k / s.m * s.w + i.1, i.2) ∈ u.signed ∨
      (u.tries D m).1.isSome ∧ (k / s.m * s.w + i.1, i.2) = (u.now, m) := fun k i a b => by
    simp only [spent] at a
    split_ifs at a with c
    · obtain ⟨o, c, rfl⟩ := c
      cases a
      refine .inr ⟨choose_tried c b, ?_⟩
      rw [h.ix m (sp ▸ List.mem_append_left _ c), key_run r]; exact Prod.ext (Nat.div_add_mod' ..) rfl
    · exact .inl (h.logged k i a b)
  unfold Abs.sign
  split_ifs with e
  · refine ⟨?_, fun e => if_pos e, fun k a => fr k (live_tick a), fun k i a b => (lg k i a b).elim (.tail _) fun c => c.2 ▸ .head _⟩
    simp only [Abs.tick, later]; split_ifs; exacts [.nil, List.nodup_finRange _, nd.2.1]
  · exact ⟨nd.2.1, fun e => absurd l (not_lt.2 e), fr, fun k i a b => (lg k i a b).resolve_right fun c => e c.1⟩
theorem Inv.step (h : u.Inv D) (x) : (u.step D x).Inv D := by
  cases x <;> simp only [Abs.step] <;> (try split_ifs with c) <;> try exact ⟨h.1, h.2, h.3, h.4⟩
  exacts [h.sign (not_le.1 fun e => c (.inr e)) _, h.tick]
theorem inv_start : (start : Abs s Msg).Inv D := ⟨List.nodup_finRange _, fun e => absurd e (not_le.2 (Nat.pos_of_neZero _)), fun _ _ => rfl, fun _ _ e => by cases e⟩
end Abs

/-- The digest point of a key at its own clock. -/
def dpt (y : Name s → Node) (v : s.Key × Ix s Msg × Fin s.tries) : Point s Msg :=
  .digest v.1 (ck y v.1 v.2.1.1) (.ofNat _ (v.1 / s.m * s.w + v.2.1.1)) v.2.1.2 v.2.2
theorem slot_lt (k : s.Key) (j : Fin s.w) : k / s.m * s.w + j < s.N :=
  calc _ < (k / s.m + 1) * s.w := by rw [add_mul, one_mul]; exact Nat.add_lt_add_left j.2 _
    _ ≤ _ := Nat.mul_le_mul_right _ (run_lt k)
theorem dpt_inj {y y' : Name s → Node} {v v' : s.Key × Ix s Msg × Fin s.tries} (e : dpt y v = dpt y' v') : v = v' := by
  obtain ⟨k, ⟨j, m⟩, c⟩ := v
  obtain ⟨k', ⟨j', m'⟩, c'⟩ := v'
  simp only [dpt, Point.digest.injEq] at e
  obtain ⟨rfl, -, e, rfl, rfl⟩ := e
  have := congrArg Fin.val e
  rw [ofNat_val (slot_lt _ _), ofNat_val (slot_lt _ _)] at this
  rw [show j = j' from Fin.ext (by omega)]
theorem dpt_slot (y : Name s → Node) {t : ℕ} (l : t < s.N) (o m c) :
    dpt y (s.key (t / s.w) o, (.ofNat _ t, m), c) = .digest (Msg := Msg) (s.key (t / s.w) o) (ck y (s.key (t / s.w) o) (t % s.w)) (.ofNat _ t) m c := by
  simp only [dpt, key_run (slot_run l), Fin.val_ofNat, Nat.div_add_mod']
def rows (g : Point s Msg → Node) (y : Name s → Node) : Rows s Msg := fun k i c => g (dpt y (k, i, c))
/-- The owner's algorithm follows the game on values. -/
theorem Holds.sign {g : Point s Msg → Node} {y} (h : Holds g y) {u : Abs s Msg} (i : u.Inv (rows g y)) (c : ¬ u.Shut) (m) :
    sign (M := Id) g (conc y u.now u.rest) m =
      (u.reply y (rows g y) (.sign m), conc y (u.sign (rows g y) m).now (u.sign (rows g y) m).rest) := by
  have l : u.now < s.N := not_le.1 fun e => c (.inr e)
  have sp : (u.tries (rows g y) m).2.2 ++ (u.tries (rows g y) m).2.1 = u.rest := choose_split
  have e := h.spend l u.rest m u.rest
  have e' : choose (fun o c => g (.digest (s.key (u.now / s.w) o) (ck y (s.key (u.now / s.w) o) (u.now % s.w)) (.ofNat _ u.now) m c)) u.rest =
      u.tries (rows g y) m := choose_congr fun o a => funext fun c => by
    rw [i.ix m (sp ▸ List.mem_append_left _ a), rows, dpt_slot y l]
  simp only [e'] at e
  have f : ∀ r : Option (Sig s) × List (Entry s), Clock.spend (M := Id) g (conc y u.now u.rest) m (conc y u.now u.rest).keys = r → Clock.sign (M := Id) g (conc y u.now u.rest) m =
      (r.1, if r.1.isSome then Clock.tick (M := Id) g { conc y u.now u.rest with keys := r.2 } else { conc y u.now u.rest with keys := r.2 }) := by
    rintro _ rfl; rfl
  rw [f _ e]
  simp only [Abs.reply, if_neg c, Abs.sign, Option.isSome_map]
  refine Prod.ext (Option.map_congr fun r a => ?_) ?_
  · rw [i.ix m (sp ▸ List.mem_append_left _ (choose_some a).1)]; rfl
  · split_ifs
    · exact h.tick' l _
    · rfl
end Vrf.Hash.Clock
