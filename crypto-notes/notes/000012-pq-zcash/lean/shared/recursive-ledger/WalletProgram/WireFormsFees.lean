import WalletProgram.FreeFrames
/-! Wire forms in the program come from its own prover; fees from fee0 and bumps. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
structure Wp (E : Env) where
  (w : E.Wi → Prop) (f : E.P → Nat → Prop) (z : E.I → E.P → Prop)
  (f0 : ∀ p a k ch an, f p (E.fee0 a k ch p an)) (up : ∀ {p x cs l s an y}, (x ≠ 0 → f p x) → E.retry p x cs l s an = .bump y → y ≠ 0 → f p y)
variable {E : Env} (Y : Wp E)
def Lq (q : E.Q) : Prop := (∀ x ∈ q.last, Y.w x.1) ∧ (q.fee ≠ 0 → Y.f q.plan q.fee) ∧ Y.z q.rid q.plan
def Lh (h : Held E) : Prop := (∀ x ∈ h.w, Y.w x.1) ∧ Y.f h.q.plan h.q.fee ∧ Y.z h.q.rid h.q.plan
structure Wr (s : State E) : Prop where (pend : ∀ q ∈ s.pend, Lq Y q) (held : ∀ h ∈ s.held, Lh Y h.2)
def Po : Out E → Prop | .pack _ w _ _ => Y.w w | .make _ q .. => Y.f q.plan q.fee ∧ Y.z q.rid q.plan | _ => True
def Wo (r : R E) : Prop := Wr Y r.1 ∧ ∀ o ∈ r.2, Po Y o
def Wp.Fn : Prop := ∀ r p p', Y.z r p → Y.z r p' → p = p'
variable {Y} {s : State E} {c : Ctx E} {q : E.Q}
theorem nil_ {α} {p : α → Prop} : ∀ a ∈ [], p a := nofun
theorem Wo.then {r f} (a : Wo Y r) (b : ∀ s, Wr Y s → Wo Y (f s)) : Wo Y (r.then f) := ⟨(b _ a.1).1, fun o m => (mem_append.1 m).elim (a.2 o) ((b _ a.1).2 o)⟩
theorem Wo.then' {r f} (a : Wo Y r) (b : Wo Y (f r.1)) : Wo Y (r.then f) := ⟨b.1, fun o m => (mem_append.1 m).elim (a.2 o) (b.2 o)⟩
theorem Wo.each {α} {f : α → State E → R E} {l} (h : ∀ a ∈ l, ∀ s, Wr Y s → Wo Y (f a s)) (i : Wr Y s) : Wo Y (each l s f) := by
  unfold LedgerRules.ConsentProgram.each; have : Wo Y (s, []) := ⟨i, nil_⟩; generalize ((s, []) : R E) = r at this
  induction l generalizing r with | nil => exact this | cons a l ih => exact ih (fun b m => h b (mem_cons_of_mem _ m)) _ (this.then (h a mem_cons_self))
theorem Wr.upd (i : Wr Y s) (m : Lq Y q) : ∀ x ∈ (s.upd q).pend, Lq Y x := fun x u => by obtain ⟨y, v, rfl⟩ := mem_map.1 u; split; exact m; exact i.pend y v
theorem Wr.flt (i : Wr Y s) {p} : ∀ h ∈ s.held.filter p, Lh Y h.2 := fun h u => i.held h (mem_filter.1 u).1
theorem Wr.map (i : Wr Y s) {f : E.Q → E.Q} (h : ∀ y, Lq Y y → Lq Y (f y)) : ∀ x ∈ s.pend.map f, Lq Y x := forall_mem_map.2 fun y v => h y (i.pend y v)
theorem cons_ {α} {p : α → Prop} {a l} (x : p a) (y : ∀ b ∈ l, p b) : ∀ b ∈ a :: l, p b := forall_mem_cons.2 ⟨x, y⟩
theorem po_map {α} {l : List α} {f : α → Out E} (h : ∀ a, Po Y (f a)) : ∀ o ∈ l.map f, Po Y o := forall_mem_map.2 fun a _ => h a
theorem arm_wo (i : Wr Y s) {j h w} (a : Lh Y h) (y : Y.w w) : Wo Y (arm c s j h w) := ⟨⟨i.pend, cons_ ⟨fun _ u => by cases u; exact y, a.2⟩ i.flt⟩, one trivial⟩
theorem form_wo (i : Wr Y s) (m : Lq Y q) {f n} (e : f ≠ 0 → Y.f q.plan f) : Wo Y (form c s q f n) := by
  have fe (a k ch an) : Y.f q.plan (if f = 0 then E.fee0 a k ch q.plan an else f) ∧ Y.z q.rid q.plan := ⟨by split; exact Y.f0 ..; exact e ‹_›, m.2.2⟩
  unfold form; dsimp only; split; exact ⟨i, nil_⟩; split; exact ⟨⟨i.upd m, i.held⟩, one trivial⟩; split
  · rename_i z; exact arm_wo (by exact ⟨i.upd m, i.flt⟩) ⟨nofun, fe ..⟩ (m.1 _ (Option.filter_eq_some_iff.1 z).1)
  · exact ⟨⟨i.upd m, cons_ (by cases n <;> exact ⟨nofun, fe ..⟩) i.flt⟩, one (by cases q.deleg; exact fe ..; trivial)⟩
theorem poll_wo (i : Wr Y s) (m : Lq Y q) : Wo Y (poll c s q) := by
  unfold poll; split; exact ⟨i, nil_⟩; dsimp only; generalize take .. = l; exact ⟨⟨i.upd m, i.held⟩, by dsimp only; split; exact one trivial; exact po_map fun _ => trivial⟩
theorem poll_has (m : q ∈ s.pend) : ∃ y ∈ (poll c s q).1.pend, y.rid = q.rid ∧ y.plan = q.plan := by
  unfold poll; split; exact ⟨q, m, rfl, rfl⟩; exact ⟨_, mem_map_of_mem m, by simp⟩
theorem try_up (m : Lq Y q) {k y} (h : try' k q = .bump y) : y ≠ 0 → Y.f q.plan y := by unfold try' at h; dsimp only at h; split at h; cases h; exact Y.up m.2.1 h
attribute [local irreducible] form poll arm try'
theorem care_wo (m : Lq Y q) s (i : Wr Y s) : Wo Y (care c q s) := by
  unfold care; dsimp only; split; exact ⟨i, nil_⟩; generalize e : (@ite _ _ (_) Try.resend _) = tt
  have u (y) (h : tt = .bump y) : y ≠ 0 → Y.f q.plan y := by subst e; split at h; cases h; exact try_up m h
  clear e; repeat' split
  all_goals first | exact form_wo i m m.2.1 | exact form_wo i m (u _ rfl) | exact poll_wo i m | exact ⟨i, nil_⟩ | exact ⟨i, one trivial⟩ | exact ⟨⟨i.upd m, i.held⟩, one trivial⟩ | exact Wo.then ⟨⟨i.1, i.2⟩, nil_⟩ fun _ j => form_wo j m m.2.1 | exact Wo.then ⟨⟨i.1, i.2⟩, one trivial⟩ fun _ j => form_wo j m m.2.1
theorem fire_wo (fn : Y.Fn) {h} (a : Lh Y h.2) s (i : Wr Y s) : Wo Y (fire c h s) := by
  unfold fire; split; rotate_left; exact ⟨i, nil_⟩
  rename_i q _ z f; have y := a.1 _ z; have j : Wr Y { s with held := s.held.filter (·.1 ≠ h.1) } := ⟨i.1, i.flt⟩; have m := i.1 _ (file_inv f).1
  have e : Y.f q.plan h.2.q.fee := fn _ _ _ a.2.2 ((file_inv f).2 ▸ m.2.2) ▸ a.2.1
  dsimp only; split; exact ⟨i, nil_⟩; split; exact arm_wo i (by exact a) y
  split; exact ⟨⟨j.upd ⟨fun _ u => by cases u; exact y, fun _ => e, m.2.2⟩, j.2⟩, cons_ trivial (one y)⟩
  refine form_wo j m ?_; unfold want; repeat' split
  all_goals first | exact m.2.1 | exact fun _ => e | exact try_up m ‹_›
theorem side_wo (i : Wr Y s) {m} : Wo Y (side c s m) := by unfold side; split; exact ⟨i, nil_⟩; exact ⟨⟨i.1, i.2⟩, po_map fun _ => trivial⟩
theorem bal_wo s (i : Wr Y s) : Wo Y (bal c s) := ⟨i, one trivial⟩
theorem fires_wo (fn : Y.Fn) s (i : Wr Y s) : Wo Y (each s.held s (fire c)) := .each (fun h m => fire_wo fn (i.2 h m)) i
theorem tend_wo (fn : Y.Fn) (i : Wr Y s) {k} : Wo Y (tend c s k) :=
  (((side_wo (by exact ⟨fun q u => i.1 q (mem_filter.1 u).1, i.flt⟩)).then (fires_wo fn)).then fun _ j => .each (fun q m => care_wo (j.1 q m)) j).then bal_wo
theorem shut_lq (y : E.Q) (h : Lq Y y) : Lq Y (shut y) := by unfold shut; split <;> exact h
theorem keys_wo (i : Wr Y s) {k} (l : s.core = none → ∀ x ∈ (keys s k).1.pend, Lq Y x) : Wo Y (keys s k) := by
  unfold keys at *; split; exact ⟨i, nil_⟩; rw [if_neg ‹_›] at l; exact ⟨⟨l (by simp_all), i.2⟩, one trivial⟩
theorem go_wo (i : Wr Y s) (m : Lq Y q) {k} : Wo Y (go c s k q) := by
  unfold go; extract_lets q' s0 t; have j : Wr Y t := ⟨Wr.upd (by exact ⟨i.map fun _ => id, i.2⟩) m, i.2⟩; have m' : Lq Y q' := m; split; exact form_wo j m' m.2.1; exact poll_wo j m'
def Zr (Y : Wp E) (r : R E) : Prop := (∀ x ∈ r.1.pend, Y.z x.rid x.plan) → Wo Y r
theorem pay_wo (i : Wr Y s) {k x} : Zr Y (pay c s k x) := by
  unfold pay; dsimp only; repeat' split
  all_goals first | exact fun _ => ⟨⟨i.1, i.2⟩, one trivial⟩ | skip
  rename_i q z _; intro hz; have m : Lq Y q := by
    have t {s : State E} (h : ∀ x ∈ (poll c s q).1.pend, Y.z x.rid x.plan) (m : q ∈ s.pend) : Y.z q.rid q.plan := by obtain ⟨y, a, b, d⟩ := poll_has (c := c) m; exact b ▸ d ▸ h y a
    have := t hz (mem_append_right _ (mem_singleton_self q))
    have z := (Option.filter_eq_some_iff.1 z).1; simp only [St.build, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at z; obtain ⟨-, _, -, rfl⟩ := z; exact ⟨nofun, (absurd rfl ·), this⟩
  exact Wo.then ⟨⟨forall_mem_append.2 ⟨i.map fun _ => id, one m⟩, i.2⟩, cons_ trivial (one trivial)⟩ fun _ j => poll_wo j m
theorem elimq {α β} {p : β → Prop} {o : Option α} {a f} (x : p a) (y : ∀ z, o = some z → p (f z)) : p (o.elim a f) := by cases o; exact x; exact y _ rfl
attribute [local irreducible] pay go side bal tend each keys care fire
theorem Wr.z (i : Wr Y s) {t : State E} {o} (n : ∀ y ∈ o, Po Y y := by first | exact nil_ | exact one trivial | exact po_map fun _ => trivial) (a : t.pend = s.pend := by rfl) (b : t.held = s.held := by rfl) : Wo Y (t, o) := ⟨⟨a ▸ i.1, b ▸ i.2⟩, n⟩
theorem user_wo (i : Wr Y s) (u) : Zr Y (user c s u) := by
  unfold user; dsimp only; repeat' split
  all_goals first | contradiction | exact fun _ => side_wo i | exact fun _ => bal_wo _ i | exact fun _ => ⟨⟨i.1, i.2⟩, nil_⟩ | exact fun _ => ⟨⟨i.1, i.2⟩, one trivial⟩ | exact fun _ => ⟨⟨i.1, i.2⟩, po_map fun _ => trivial⟩ | exact fun _ => ⟨⟨i.1, nil_⟩, cons_ trivial (one trivial)⟩ | skip
  · cases f : s.file _; exact fun _ => i.z; exact fun _ => have m := i.1 _ (file_inv f).1; ⟨⟨i.upd (by exact m), i.flt⟩, nil_⟩
  · exact fun _ => (Wo.each (fun q m => care_wo (i.1 q m)) (by exact ⟨i.1, i.2⟩)).then bal_wo
  · exact elimq (pay_wo i) fun q f _ => go_wo i (i.1 q (mem_reverse.1 (mem_of_find?_eq_some f)))
  · exact fun _ => i.z (forall_mem_flatMap.2 fun _ _ => po_map fun _ => trivial)
  · exact elimq (fun _ => i.z) fun _ _ => pay_wo i
  all_goals exact elimq (fun _ => i.z) fun q f _ => go_wo i (i.1 q (file_inv f).1)
theorem act_wo (i : Wr Y s) (k : s.core ≠ none) (x) (fn : Y.Fn) (md : ∀ j w k, x = .made j (some w) k → Y.w w) (hz : ∀ u, x = .user u → ∀ y ∈ (act c s x).1.pend, Y.z y.rid y.plan) : Wo Y (act c s x) := by
  have z := @i.z
  cases x
  case user u => exact user_wo i u (hz u rfl)
  all_goals clear hz; unfold act; dsimp only
  case part => repeat' split
               all_goals exact z
  case card =>
    split; exact z; split; split; exact z; exact elimq z fun _ _ => keys_wo (by exact ⟨i.1, i.2⟩) (absurd · k)
    split; exact z
    exact Wo.then' z (elimq z fun _ _ => keys_wo (by exact ⟨i.1, i.2⟩) (absurd · k))
  case pressed =>
    split; rotate_left; exact z
    rename_i q _ f; have m := i.1 q (file_inv f).1; split; exact z; split
    · exact Wo.then ⟨⟨i.upd (by exact m), i.2⟩, one trivial⟩ fun _ j => by split; exact form_wo j (by exact m) m.2.1; exact ⟨j, nil_⟩
    · split; exact ⟨⟨i.upd (by exact m), i.2⟩, one trivial⟩; split; exact z; split; exact z; exact poll_wo (by exact ⟨i.1, i.2⟩) m
  case tip => split; exact z; exact (bal_wo _ i).then fun _ j => ⟨j, po_map fun _ => trivial⟩
  case blocks => split; exact z; exact Wo.then (z (cons_ trivial (by split; exact one trivial; exact nil_))) fun _ j => tend_wo fn j
  case feed => split; exact z; exact (tend_wo fn (by exact ⟨i.1, i.2⟩)).then fun _ j => ⟨j, one trivial⟩
  case proved => split; rotate_left; exact z; rename_i e; have a := i.2 _ (look (Option.filter_eq_some_iff.1 e).1); exact ⟨⟨i.1, cons_ a i.flt⟩, one a.2⟩
  case made =>
    split; rotate_left; exact z; rename_i e; have a := i.2 _ (look (Option.filter_eq_some_iff.1 e).1); generalize e : Option.getD .. = t
    have j : Wr Y t := by subst e; cases f : s.file _; exact i; exact have m := i.1 _ (file_inv f).1; ⟨i.upd (by exact m), i.2⟩
    exact elimq ⟨⟨j.1, j.flt⟩, one trivial⟩ fun w u => arm_wo j a (md _ w _ (by rw [(Option.filter_eq_some_iff.1 u).1]))
  case aux => split; exact z; exact side_wo i
  case wake => exact fires_wo fn _ i
theorem step_pend {x} : (step c s x).1.pend = (act c (wk c s) x).1.pend := by show ((act c (wk c s) x).then _).1.pend = _; unfold R.then; dsimp only; split <;> rfl
theorem step_wo (i : Wr Y s) (k : s.core ≠ none) (x) (fn : Y.Fn) (md : ∀ j w k, x = .made j (some w) k → Y.w w) (hz : ∀ u, x = .user u → ∀ y ∈ (step c s x).1.pend, Y.z y.rid y.plan) : Wo Y (step c s x) := by
  rw [step_pend] at hz; refine Wo.then (act_wo (s := wk c s) ?_ ?_ x fn md hz) fun _ j => by split; exact ⟨j, nil_⟩; exact ⟨⟨j.1, j.2⟩, one trivial⟩
  · unfold wk; split; exact ⟨i.map shut_lq, nil_⟩; exact ⟨i.1, i.2⟩
  · unfold wk; split; simpa using k; exact k
end LedgerRules.ConsentProgram
