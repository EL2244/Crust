import WalletProgram.OnceFrames
/-! LIVE, lock clause: who sets the flags stop and nay. No invariant is needed. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
variable {E : Env} {c : Ctx E} {s : State E} {P : E.I × E.I × E.P → Bool → Bool → Prop}
abbrev Pq (P : E.I × E.I × E.P → Bool → Bool → Prop) (q : E.Q) : Prop := P q.id q.stop q.nay
def Ld (P : E.I × E.I × E.P → Bool → Bool → Prop) (s : State E) : Prop := s.core = none → ∀ k, ∀ d ∈ s.load k, ∀ q ∈ d.2.1, Pq P q
/-- P of every file held, or still to be loaded -/
def All (P : E.I × E.I × E.P → Bool → Bool → Prop) (s : State E) : Prop := (∀ q ∈ s.pend, Pq P q) ∧ Ld P s
def Mono (P : E.I × E.I × E.P → Bool → Bool → Prop) : Prop := ∀ p a b, P p a b → P p false b ∧ P p a false
theorem All.upd (a : All P s) {q} (b : Pq P q) : All P (s.upd q) := ⟨fun y u => by obtain ⟨x, w, rfl⟩ := mem_map.1 u; split; exact b; exact a.1 x w, a.2⟩
theorem All.mono {Q} (a : All P s) (h : ∀ p x y, P p x y → Q p x y) : All Q s := ⟨fun q u => h _ _ _ (a.1 q u), fun n k d u q v => h _ _ _ (a.2 n k d u q v)⟩
theorem All.form (a : All P s) {q f n} (b : Pq P q) : All P (form c s q f n).1 := by
  unfold LedgerRules.ConsentProgram.form arm; dsimp only; repeat' split
  all_goals first | exact a | exact All.upd a (by exact b) | exact ⟨(All.upd a (by exact b)).1, fun n => by cases n⟩
theorem All.poll (a : All P s) {q} (b : Pq P q) : All P (poll c s q).1 := by unfold LedgerRules.ConsentProgram.poll; split; exact a; exact All.upd a (by exact b)
theorem All.care (a : All P s) {q} (b : Pq P q) : All P (care c q s).1 := by
  unfold LedgerRules.ConsentProgram.care; split; exact a; dsimp only; repeat' split
  all_goals first | exact a | exact a.form b | exact a.poll b | exact All.upd a (by exact b) | exact All.form (by exact a) b
theorem All.fire (a : All P s) {h} : All P (fire c h s).1 := by
  unfold LedgerRules.ConsentProgram.fire; split; rotate_left; exact a
  rename_i f; have b := a.1 _ (file_inv f).1; dsimp only; repeat' split
  all_goals first | exact a | exact All.upd (by exact a) (by exact b) | exact All.form (by exact a) b
theorem All.each {α} {f : α → State E → R E} {l} (h : ∀ x ∈ l, ∀ t, All P t → All P (f x t).1) (a : All P s) : All P (each l s f).1 :=
  fold_ind (Q := fun r : R E => All P r.1) (fun r x m q => h x m _ q) a
theorem All.cares (a : All P s) {t} (b : All P t) : All P (LedgerRules.ConsentProgram.each s.pend t (LedgerRules.ConsentProgram.care c)).1 := b.each fun x m _ u => u.care (a.1 x m)
theorem All.side (a : All P s) {m} : All P (side c s m).1 := by unfold LedgerRules.ConsentProgram.side; split <;> exact a
theorem All.tend (a : All P s) {k} : All P (tend c s k).1 := by
  unfold LedgerRules.ConsentProgram.tend; refine (fun t => All.cares t t) (All.each (fun _ _ _ u => u.fire) (All.side ⟨fun q u => a.1 q (mem_filter.1 u).1, fun n => by cases n⟩))
theorem shut_P {q : E.Q} (a : Pq P q) : Pq P (shut q) := by unfold shut; split <;> exact a
theorem All.wk (a : All P s) : All P (wk c s) := by unfold LedgerRules.ConsentProgram.wk; split; exact ⟨fun q u => let ⟨y, v, e⟩ := mem_map.1 u; e ▸ shut_P (a.1 y v), fun n => a.2 (by simpa using n)⟩; exact a
theorem All.keys (a : All P s) {k} : All P (keys s k).1 := by
  unfold LedgerRules.ConsentProgram.keys; split; exact a
  refine ⟨fun q u => ?_, nofun⟩; obtain ⟨y, v, rfl⟩ := mem_map.1 u; cases e : s.load k <;> rw [e] at v; cases v; exact shut_P (a.2 (by simp_all) k _ e y v)
def In.word : In E → Prop | .user (.pay _) | .user (.go .redo _) | .user (.go .plan _) | .user (.go .press _) => True | _ => False
attribute [local irreducible] LedgerRules.ConsentProgram.tend LedgerRules.ConsentProgram.form LedgerRules.ConsentProgram.poll LedgerRules.ConsentProgram.side LedgerRules.ConsentProgram.each LedgerRules.ConsentProgram.keys in
set_option maxHeartbeats 800000 in
theorem All.act (mo : Mono P) (a : All P s) {i} (dr : ∀ r, i = .user (.drop r) → ∀ p x y, p.1 = r → P p x y → P p true y)
    (ny : ∀ m j, i = .pressed m j none → E.n = 1 → ∀ p x y, p.1 = j → P p x y → P p x true) (nw : ¬i.word) : All P (act c s i).1 := by
  cases i
  case user u =>
    cases u
    case drop r => simp only [LedgerRules.ConsentProgram.act, user]; cases e : s.file r; exact a; have b := a.1 _ (file_inv e).1; exact All.upd a (dr r rfl _ _ _ (file_inv e).2 b)
    case rescan => simp only [LedgerRules.ConsentProgram.act, user]; split; exact ⟨a.1, fun n => a.2 (by simpa using n)⟩; exact a
    case pay => exact absurd trivial nw
    case go w _ => cases w <;> first | exact absurd trivial nw | (simp only [LedgerRules.ConsentProgram.act, user]; repeat' split
                                                                  all_goals first | exact a | exact All.cares a (by exact a) | contradiction)
    all_goals simp only [LedgerRules.ConsentProgram.act, user]; repeat' split
    all_goals first | exact a | exact a.side | contradiction
  case card m d =>
    simp only [LedgerRules.ConsentProgram.act]; repeat' split
    all_goals first | exact a | skip
    · exact elim_ (p := fun r : R E => All P r.1) a fun _ => All.keys (by exact a)
    all_goals exact elim_ (p := fun r : R E => All P r.1) a fun _ => All.keys (by exact a)
  case pressed m j g =>
    simp only [LedgerRules.ConsentProgram.act]; split; rotate_left; exact a
    rename_i q _ f; have b := a.1 _ (file_inv f).1; have b0 := (mo _ _ _ b).2; split; exact a
    generalize Option.bind .. = o; cases o <;> dsimp only
    · split
      · rename_i t; refine All.upd (by exact a) ?_; cases g; rotate_left; simp at t
        show P _ _ (_ || _); cases s.once.contains j; simpa using b; simpa using ny _ _ rfl t.1 _ _ _ (file_inv f).2 b
      repeat' split
      all_goals first | exact a | exact All.poll (by exact a) b
    · have := All.upd (s := { s with asked := s.asked.filter (· ≠ (j, m)) }) (q := { q with sigs := ‹_› :: q.sigs, nay := false }) a b0
      unfold R.then; dsimp only; split; exact this.form b0; exact this
  case made j w k =>
    simp only [LedgerRules.ConsentProgram.act]; split; rotate_left; exact a
    rename_i h _; have : All P (((s.file h.q.rid).map fun q => s.upd { q with kept := k }).getD s) := by cases e : s.file h.q.rid; exact a; have b := a.1 _ (file_inv e).1; exact All.upd a b
    exact elim_ (p := fun r : R E => All P r.1) this fun _ => this
  case wake => exact a.each fun _ _ _ u => u.fire
  all_goals simp only [LedgerRules.ConsentProgram.act]; repeat' split
  all_goals first | exact a | exact a.side | exact a.tend | exact All.tend (by exact a)
theorem All.step (mo : Mono P) (a : All P s) {i} (dr : ∀ r, i = .user (.drop r) → ∀ p x y, p.1 = r → P p x y → P p true y)
    (ny : ∀ m j, i = .pressed m j none → E.n = 1 → ∀ p x y, p.1 = j → P p x y → P p x true) (nw : ¬i.word) : All P (step c s i).1 := by
  obtain ⟨_, _, e, -⟩ := step_beat (c := c) (s := s) (i := i); rw [e]; exact a.wk.act mo dr ny nw
theorem poll_mem {q} (m : q ∈ s.pend) : q.id ∈ (poll c s q).1.sig.pl := by unfold poll; split; exact mem_map_of_mem m; exact mem_map.2 ⟨_, mem_map_of_mem m, by simp⟩
/-- her word: nothing, an old file taken up, or a new file -/
def WF (P : E.I × E.I × E.P → Bool → Bool → Prop) (c : Ctx E) (s : State E) (r : R E) : Prop := All P r.1 ∨ (∃ q ∈ s.pend, All (fun p a b => P p a b ∨ P p false b ∧ p.2.1 = q.aid ∧ p.1 ≠ q.rid) r.1) ∨
  ∃ x l q, .planned x l c.co q ∈ r.2 ∧ q.id ∈ r.1.sig.pl ∧ (∀ y ∈ s.pend, E.txid y.plan ≠ E.txid q.plan) ∧ All (fun p a b => P p a b ∨ P p false b ∧ (p.2.1 = q.aid ∨ ∃ n ∈ l, E.nid n ∈ E.ins p.2.2) ∨ p = q.id ∧ a = false ∧ b = false) r.1
theorem All.pay (mo : Mono P) (a : All P s) {k x} : WF P c s (pay c s k x) := by
  unfold LedgerRules.ConsentProgram.pay; dsimp only; repeat' split
  all_goals first | exact .inl a | skip
  rename_i l _ _ q b _; obtain ⟨b, t⟩ := Option.filter_eq_some_iff.1 b; simp only [Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at t
  have z : q.stop = false ∧ q.nay = false := by simp only [St.build, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at b; obtain ⟨-, p, -, rfl⟩ := b; exact ⟨rfl, rfl⟩
  refine .inr (.inr ⟨_, _, q, mem_append_left _ (.tail _ (.head _)), poll_mem (mem_append_right _ mem_cons_self), t.2, All.poll ⟨fun y u => (mem_append.1 u).elim (fun u => ?_) fun u => by cases mem_singleton.1 u; exact .inr (.inr ⟨rfl, z⟩), nofun⟩ (.inr (.inr ⟨rfl, z⟩))⟩)
  obtain ⟨f, v, rfl⟩ := mem_map.1 u; have o := a.1 f v; by_cases e : f.aid = q.aid; exact .inr (.inl ⟨(mo _ _ _ o).1, .inl e⟩)
  cases m : meets (S := E.sys) 0 l f; exact .inl (by simpa [e] using o)
  simp [meets] at m; obtain ⟨n, n1, n2⟩ := m; exact .inr (.inl ⟨(mo _ _ _ o).1, .inr ⟨_, mem_map_of_mem n1, n2⟩⟩)
theorem All.go (mo : Mono P) (a : All P s) {k q} (m : q ∈ s.pend) : WF P c s (go c s k q) := by
  have b := (mo _ _ _ (mo _ _ _ (a.1 q m)).1).2; refine .inr (.inl ⟨q, m, ?_⟩); unfold LedgerRules.ConsentProgram.go; dsimp only
  have : All (fun p a b => P p a b ∨ P p false b ∧ p.2.1 = q.aid ∧ p.1 ≠ q.rid) (State.upd { s with pend := s.pend.map fun y => { y with stop := y.stop || y.aid = q.aid } } { q with stop := false, nay := false }) := And.symm ⟨fun n k d u q v => .inl (a.2 n k d u q v), fun y u => by
    obtain ⟨_, v0, rfl⟩ := mem_map.1 u; obtain ⟨f, v, rfl⟩ := mem_map.1 v0; split; exact .inl b
    by_cases e : f.aid = q.aid; exact .inr ⟨(mo _ _ _ (a.1 f v)).1, e, ‹_›⟩; exact .inl (by simpa [e] using a.1 f v)⟩
  split; exact All.form (by exact ⟨this.1, nofun⟩) (.inl b); exact All.poll (by exact ⟨this.1, nofun⟩) (.inl b)
theorem All.word (mo : Mono P) (a : All P s) {u} (h : (∃ x, u = .pay x) ∨ ∃ j, u = .go .redo j) : WF P c s (user c s u) := by
  rcases h with ⟨x, rfl⟩ | ⟨j, rfl⟩ <;> unfold user <;> dsimp only <;> repeat' split
  all_goals first | exact .inl a | contradiction | skip
  · exact elim2 (p := WF P c s) (a.pay mo) fun q f => a.go mo (mem_reverse.1 (mem_of_find?_eq_some f))
  · exact elim_ (p := WF P c s) (.inl a) fun _ => a.pay mo
variable {N : HushGames.Net} {L : Link N E} {g : HushGames.Cfg N} {h : Host L g} {now co} {a : L.Eg → E.A}
theorem All.emits (mo : Mono P) : ∀ (os : List _) {h : Host L g}, All (E := L.env g) P h.s → All (E := L.env g) P (os.foldl (Host.emit · now co a) h).s := fun _ _ =>
  fold_ind (Q := fun b : Host L g => All (E := L.env g) P b.s) fun b o _ q => by
    unfold Host.emit; repeat' split
    all_goals first | exact q | exact All.step (E := L.env g) mo q nofun nofun id
theorem All.run (mo : Mono P) (z : All (E := L.env g) P h.s) {i} (dr : ∀ r, i = .user (.drop r) → ∀ p x y, p.1 = r → P p x y → P p true y := by exact nofun)
    (ny : ∀ m j, i = .pressed m j none → (L.env g).n = 1 → ∀ p x y, p.1 = j → P p x y → P p x true := by exact nofun) (nw : ¬i.word := by exact id) : All (E := L.env g) P (h.run now co a i).s :=
  All.emits mo _ (All.step (E := L.env g) mo z dr ny nw)
attribute [local irreducible] Host.run Host.lane LedgerRules.ConsentProgram.step in
/-- but for a payment: a drop stops the files of its act, a refusal marks the file that it names -/
theorem All.host (mo : Mono P) (z : All (E := L.env g) P h.s) {x} (np : ∀ j y a b c d e, x ≠ .act j (.pay y a b c) d e) (d : ∀ i, x = .drop i → ∀ y ∈ h.s.pend, y.aid = L.aid i → ∀ p a b, p.1 = y.rid → P p a b → P p true b)
    (n : ∀ m r j y, x = .rep m (r, .press j y) none → (L.env g).n = 1 → ∀ p x y, p.1 = j → P p x y → P p x true) : All (E := L.env g) P (h.step now co x).s := by
  have lane (m) : All (E := L.env g) P (h.lane now co m).s := by unfold Host.lane; exact fold_ind (Q := fun b : Host L g => All (E := L.env g) P b.s) (fun _ _ _ q => q.run mo) z
  unfold Host.step; dsimp only; split
  · exact absurd rfl (np _ _ _ _ _ _ _)
  · cases Option.bind ..; exact z; exact All.run mo (by exact z)
  · exact z.run mo
  · exact fold_ind (Q := fun b : Host L g => All (E := L.env g) P b.s) (fun b y m q => q.run mo fun _ e => by cases e; exact d _ rfl y (mem_filter.1 m).1 (by simpa using (mem_filter.1 m).2)) z
  · exact z.run mo
  · cases h.s.core; exact z; exact z.run mo
  all_goals first | exact z | exact lane _ | exact (lane _).run mo | exact z.run mo nofun (fun _ _ e => by cases e <;> exact n _ _ _ _ rfl)
end LedgerRules.ConsentProgram
