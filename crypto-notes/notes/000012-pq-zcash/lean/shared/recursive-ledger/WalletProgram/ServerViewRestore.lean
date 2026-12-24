import WalletProgram.WalletProgram
import HostLayer.ShellParts
/-! For any Env: what a server sees needs no key, and a load is a restore but for plan files. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
variable {E : Env} {c c' : Ctx E} {s t : State E}
/-- the public part: server, ids, blocks as read, tip time -/
def State.pub (s : State E) := (s.srv, s.core.map fun k => (k.v.ids, k.v.chain, k.time))
def syncs (o : List (Out E)) : List (String × Array E.I) := o.filterMap fun | .sync a b => some (a, b) | _ => none
def State.fr (s : State E) := (s.pub, s.seen, s.core.map (·.k))
def Mute (s : State E) (r : R E) : Prop := r.1.fr = s.fr ∧ syncs r.2 = []
theorem Mute.then {r f} (a : Mute s r) (b : ∀ t, Mute t (f t)) : Mute s (r.then f) := ⟨(b _).1.trans a.1, by rw [R.then, syncs, filterMap_append]; exact append_eq_nil_iff.2 ⟨a.2, (b _).2⟩⟩
theorem Mute.each {α} {f : α → State E → R E} (h : ∀ a t, Mute t (f a t)) (l) : Mute s (each l s f) := by
  unfold LedgerRules.ConsentProgram.each; have : Mute s (s, []) := ⟨rfl, rfl⟩; generalize ((s, []) : R E) = r at this
  induction l generalizing r with | nil => exact this | cons a l i => exact i _ (this.then (h a))
theorem Mute.to {r} (h : Mute t r) (e : t.fr = s.fr) : Mute s r := ⟨h.1.trans e, h.2⟩
theorem Mute.pub {r} (h : Mute s r) : r.1.pub = s.pub := congrArg Prod.fst h.1
theorem Mute.seen {r} (h : Mute s r) : r.1.seen = s.seen := congrArg (·.2.1) h.1
theorem on_core {k} (h : s.on c = some k) : s.core = some k := (Option.filter_eq_some_iff.1 h).1
theorem no_sync {α} {l : List α} {f : α → Out E} (h : ∀ a, syncs [f a] = []) : syncs (l.map f) = [] := by
  induction l with | nil => rfl | cons a l i => exact (filterMap_append (l := [f a])).trans (append_eq_nil_iff.2 ⟨h a, i⟩)
theorem form_mute {q fee n} : Mute s (form c s q fee n) := by
  unfold form; split; exact ⟨rfl, rfl⟩
  rename_i k o; dsimp only; split; exact ⟨rfl, rfl⟩
  rename_i m k' e; obtain ⟨-, -, -, -, rfl⟩ := out_eq (made_eq (Option.filter_eq_some_iff.1 e).1).1
  split <;> refine ⟨by simp only [State.fr, State.pub, arm, State.upd, on_core o]; rfl, ?_⟩; rfl; cases q.deleg <;> rfl
theorem poll_mute {q} : Mute s (poll c s q) := by
  unfold poll; split; exact ⟨rfl, rfl⟩
  refine ⟨rfl, ?_⟩; dsimp only; generalize take _ _ = l; split; rfl; exact no_sync fun _ => rfl
theorem care_mute {q} : Mute s (care c q s) := by
  unfold care; split; exact ⟨rfl, rfl⟩
  dsimp only; repeat' split
  all_goals first | exact ⟨rfl, rfl⟩ | exact form_mute | exact poll_mute | exact .then ⟨rfl, rfl⟩ fun _ => form_mute
theorem fire_mute {h} : Mute s (fire c h s) := by
  unfold fire; repeat' (first | split | dsimp only)
  all_goals first | exact ⟨rfl, rfl⟩ | exact form_mute.to rfl
theorem side_mute {m} : Mute s (side c s m) := by unfold side; split; exact ⟨rfl, rfl⟩; exact ⟨rfl, no_sync fun _ => rfl⟩
theorem tend_mute {k} : Mute { s with core := some k } (tend c s k) := by
  unfold tend; refine Mute.then (Mute.then (Mute.then (side_mute.to rfl) fun _ => ?_) fun _ => ?_) fun _ => ⟨rfl, rfl⟩
  exact .each (fun _ _ => fire_mute) _; exact .each (fun _ _ => care_mute) _
theorem go_mute {k q} (o : s.core = some k) : Mute s (go c s k q) := by
  unfold go; dsimp only; split <;> first | refine form_mute.to ?_ | refine poll_mute.to ?_
  all_goals simp only [State.fr, State.pub, State.upd, o]; rfl
theorem pay_mute {k x} (o : s.core = some k) : Mute s (pay c s k x) := by
  unfold pay; repeat' (first | split | dsimp only)
  all_goals first | exact ⟨rfl, rfl⟩ | exact .then ⟨by simp only [State.fr, State.pub, o]; rfl, rfl⟩ fun _ => poll_mute
/-- inputs that servers make, or that name a server -/
def In.loud : In E → Bool | .tip _ | .blocks .. | .feed .. | .user (.server _) | .user .rescan => true | _ => false
theorem elim_mute {α} {o : Option α} {a f} (x : Mute s a) (y : ∀ z, Mute s (f z)) : Mute s (o.elim a f) := by cases o; exact x; exact y _
theorem act_mute {i} (k : s.core.isSome) (l : In.loud i = false) : Mute s (act c s i) := by
  cases i <;> try cases l
  case user u =>
    cases u <;> (try cases l) <;> simp only [act, user] <;> repeat' (first | split | dsimp only)
    all_goals first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, no_sync fun _ => rfl⟩ | exact side_mute | exact .then ((Mute.each (fun _ _ => care_mute) _).to rfl) fun _ => ⟨rfl, rfl⟩ | exact go_mute (on_core ‹_›) | exact pay_mute (on_core ‹_›) | contradiction | skip
    all_goals first | exact elim_mute (pay_mute (on_core ‹_›)) fun _ => go_mute (on_core ‹_›) | exact elim_mute ⟨rfl, rfl⟩ fun _ => go_mute (on_core ‹_›) | exact elim_mute ⟨rfl, rfl⟩ fun _ => pay_mute (on_core ‹_›) | skip
    · rename_i i; cases s.file i <;> exact ⟨rfl, rfl⟩
    · refine ⟨rfl, filterMap_eq_nil_iff.2 fun x m => ?_⟩; obtain ⟨_, -, m⟩ := mem_flatMap.1 m; obtain ⟨_, -, rfl⟩ := mem_map.1 m; rfl
  case card m d =>
    simp only [act]; repeat' (first | split | dsimp only)
    all_goals first | exact ⟨rfl, rfl⟩ | exact absurd (Or.inl k) ‹¬(_ ∨ _)› | skip
    rename_i o _; cases o; exact ⟨rfl, rfl⟩; simp only [R.then, Option.elim, keys, k]; exact ⟨rfl, rfl⟩
  case made j w kp =>
    simp only [act]; split; rotate_left; exact ⟨rfl, rfl⟩
    rename_i h _; cases s.file h.q.rid <;> exact elim_mute ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩
  all_goals simp only [act]; repeat' (first | split | dsimp only)
  all_goals first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, no_sync fun _ => rfl⟩ | exact side_mute | exact poll_mute.to rfl | exact .each (fun _ _ => fire_mute) _ | exact .then ⟨rfl, rfl⟩ fun _ => form_mute | exact .then ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩
def wakeUp (c : Ctx E) (s : State E) : State E := if c.now < s.seen ∨ s.seen + E.gap < c.now then
  { s with core := s.core.map fun k => if c.now < s.seen then boot k.k k.v else k.sleep, pend := s.pend.map shut, held := [], rds := [], asked := [], beat := 0, ok := 0, sureOf := [], seen := c.now } else { s with seen := c.now }
theorem step_eq (i) : (step c s i).1.pub = (act c (wakeUp c s) i).1.pub ∧ syncs (step c s i).2 = syncs (act c (wakeUp c s) i).2 := by
  unfold step wakeUp; generalize act c _ i = r; simp only [R.then, syncs, filterMap_append]; split <;> exact ⟨rfl, append_nil _⟩
theorem wake_pub (m : s.seen ≤ c.now) : (wakeUp c s).pub = s.pub := by
  unfold wakeUp; split; rotate_left; rfl
  simp only [State.pub, Nat.not_lt.2 m, if_false]; cases s.core <;> rfl
/-- QUIET, private half: with keys in and a clock that does not run back, no user, device, prover or timer input moves the public part or asks a server for blocks -/
theorem step_mute {i} (k : s.core.isSome) (m : s.seen ≤ c.now) (l : In.loud i = false) : (step c s i).1.pub = s.pub ∧ syncs (step c s i).2 = [] := by
  have p := wake_pub m; have a := act_mute (c := c) (s := wakeUp c s) (by have := congrArg (·.2.isSome) p; simpa [State.pub, k] using this) l
  exact ⟨(step_eq i).1.trans (a.pub.trans p), (step_eq i).2.trans a.2⟩
theorem takes_pub {S : Sys} {k k' : S.K} : ∀ {xs : List (Offer S)} {v v' : View S}, (v.ids, v.chain) = (v'.ids, v'.chain) →
    (xs.foldlM (View.take k) v).map (fun w => (w.ids, w.chain)) = (xs.foldlM (View.take k') v').map fun w => (w.ids, w.chain)
  | [], _, _, e => congrArg some e
  | x :: xs, v, v', e => by
    obtain ⟨a, b⟩ := Prod.mk.inj e; simp only [foldlM_cons, View.take, View.tip, a, b]; by_cases h : x.1.par = v'.ids.back?.getD S.gen <;> simp only [h, ite_true, ite_false]; rotate_left; rfl
    cases x.2 v'.chain; rfl; exact takes_pub (by simp only [View.push, a, b])
/-- QUIET, public half (full hosts): two hosts with any keys, notes, files, advice and coins answer a server's message alike -/
theorem step_twin {i} (f : E.stream = false) (e : s.pub = t.pub) (m : s.seen ≤ c.now) (m' : t.seen ≤ c'.now) (w : E.work c.a = E.work c'.a) (l : In.loud i = true) :
    (step c s i).1.pub = (step c' t i).1.pub ∧ syncs (step c s i).2 = syncs (step c' t i).2 := by
  rw [(step_eq i).1, (step_eq i).2, (step_eq i).1, (step_eq i).2]; have e := (wake_pub m).trans (e.trans (wake_pub m').symm)
  generalize wakeUp c s = s at e; generalize wakeUp c' t = t at e; obtain ⟨sv, e2⟩ := Prod.mk.inj e
  cases i <;> try cases l
  case user u => cases u <;> (try cases l) <;> simp only [act, user, f] <;> first | exact ⟨e, rfl⟩ | exact ⟨Prod.ext rfl e2, trivial⟩
  case feed => simp only [act, f, Bool.false_and, Option.filter_eq_none_iff.2 fun _ _ => Bool.false_ne_true]; exact ⟨e, rfl⟩
  case tip => simp only [act, sv]; split; exact ⟨e, rfl⟩
              refine ⟨e, ?_⟩; simp only [R.then, bal]; cases a : s.core <;> cases b : t.core <;> simp_all [syncs, State.sync]
  case blocks g bs top =>
    simp only [act]; cases a : s.core <;> cases b : t.core <;> simp only [a, b, Option.map, reduceCtorEq] at e2; exact ⟨e, rfl⟩
    rename_i k k'; simp only [Option.some.injEq, Prod.mk.injEq] at e2; simp only [Option.filter_some, e2.1, e2.2.2, w]; generalize (_ && bs.all _) = p; cases p; exact ⟨e, rfl⟩
    have z := takes_pub (k := k.k) (k' := k'.k) (xs := bs.map fun x => (hdOf x.1, E.read x.1 x.2)) (v := k.v.cut g) (v' := k'.v.cut g) (by simp only [View.cut, e2.1, e2.2.1])
    simp only [ite_true, Option.bind_some]
    have no {k : St E.sys} {xs n} (h : k.adopt g xs n = none) : xs.foldlM (View.take k.k) (k.v.cut g) = none := by simpa [St.adopt] using h
    cases x : k.adopt g _ _ <;> cases y : k'.adopt g _ _ <;> dsimp only
    · exact ⟨e, rfl⟩
    · rw [no x, (adopt_eq y).2.1] at z; cases z
    · rw [no y, (adopt_eq x).2.1] at z; cases z
    · rw [(adopt_eq x).2.1, (adopt_eq y).2.1] at z; obtain ⟨u, v⟩ := Prod.mk.inj (Option.some.inj z); have tm := (adopt_eq x).2.2.1.trans (adopt_eq y).2.2.1.symm
      have sa (x y : List (Out E)) : syncs (x ++ y) = syncs x ++ syncs y := filterMap_append
      simp only [R.then, sa]; refine ⟨tend_mute.pub.trans (.trans ?_ tend_mute.pub.symm), ?_⟩; simp only [State.pub, sv, Option.map, u, v, tm]
      rw [tend_mute.2, tend_mute.2]; simp only [State.sync, sv, u, tm]
/-- a streaming host names ids to its engine at boot and at the user's rescan only -/
theorem stream_mute {i} (f : E.stream = true) (k : s.core.isSome) (m : s.seen ≤ c.now) (r : i ≠ .user .rescan) : syncs (step c s i).2 = [] := by
  cases l : In.loud i; exact (step_mute k m l).2
  rw [(step_eq i).2]; cases i <;> try cases l
  case user u => cases u <;> first | cases l; rfl | exact absurd rfl r | cases l
  case true.tip => simp only [act, f, true_or, ite_true]; rfl
  case true.blocks => simp only [act, f, Bool.not_true, Bool.false_and, Option.filter_eq_none_iff.2 fun _ _ => Bool.false_ne_true]; rfl
  case true.feed => simp only [act]; split; rfl; refine (Mute.then tend_mute fun _ => ⟨rfl, ?_⟩).2; rfl
/-! A load is a restore but for files. -/
def Idle (s : State E) : Prop := s.held = [] ∧ s.asked = [] ∧ s.tried = [] ∧ s.rds = [] ∧ s.ok = 0 ∧ s.sureOf = [] ∧ ∃ k ∈ s.core, k.armed = []
def State.bare (s : State E) : State E := { s with core := none, pend := [], x := E.x0, seen := 0, top := 0, beat := 0, synced := true }
def Out.soft : Out E → Bool | .sync .. | .aux .. | .ask .plan _ | .bal .. | .note _ | .timer _ | .save => true | _ => false
def In.peer : In E → Bool | .user _ | .part .. | .card .. => false | _ => true
def Soft (s : State E) (r : R E) : Prop := Idle r.1 ∧ r.1.bare = s.bare ∧ (∀ q ∈ r.1.pend, ∃ p ∈ s.pend, q.plan = p.plan) ∧ r.2.all Out.soft = true
theorem Soft.nil (i : Idle s) {o} (h : o.all Out.soft = true) : Soft s (s, o) := ⟨i, rfl, fun q m => ⟨q, m, rfl⟩, h⟩
theorem Soft.then {r f} (a : Soft s r) (b : Soft r.1 (f r.1)) : Soft s (r.then f) :=
  ⟨b.1, b.2.1.trans a.2.1, fun q m => let ⟨p, u, e⟩ := b.2.2.1 q m; let ⟨y, v, g⟩ := a.2.2.1 p u; ⟨y, v, e.trans g⟩, by rw [R.then, all_append, a.2.2.2, b.2.2.2]; rfl⟩
theorem side_soft (i : Idle s) {m} : Soft s (side c s m) := by
  unfold side; split; exact .nil i rfl; exact ⟨i, rfl, fun q m => ⟨q, m, rfl⟩, by simp [Out.soft]⟩
theorem upd_soft (i : Idle s) {q p} (m : p ∈ s.pend) (e : q.plan = p.plan) {o} (h : o.all Out.soft = true) : Soft s (s.upd q, o) :=
  ⟨i, rfl, fun x u => by obtain ⟨y, v, rfl⟩ := mem_map.1 u; split; exact ⟨p, m, e⟩; exact ⟨y, v, rfl⟩, h⟩
theorem form_soft (i : Idle s) {q p fee n} (m : p ∈ s.pend) (e : q.plan = p.plan) : Soft s (form c s q fee n) := by
  unfold form; split; exact .nil i rfl
  rename_i k o; obtain ⟨k', o', z⟩ := i.2.2.2.2.2.2; cases (on_core o).symm.trans o'; dsimp only; split; exact upd_soft i m (by exact e) rfl
  rename_i e; have := (out_eq (made_eq (Option.filter_eq_some_iff.1 e).1).1).1; simp [St.gate, St.attended, z] at this
theorem cares_soft (i : Idle s) : Soft s (each s.pend s (care c)) := by
  unfold each; have h := Soft.nil i (o := []) rfl; have u : ∀ q ∈ s.pend, q ∈ s.pend := fun _ => id
  revert h u; generalize ((s, []) : R E) = r; suffices ∀ (l : List E.Q) (r : R E), Soft s r → (∀ q ∈ l, q ∈ s.pend) → Soft s (l.foldl (fun r a => r.then (care c a)) r) from this _ r
  intro l; induction l with | nil => exact fun _ h _ => h | cons q l ih => ?_
  refine fun r h u => ih _ ?_ fun x m => u x (mem_cons_of_mem _ m); show Soft s ((care c q r.1).1, r.2 ++ (care c q r.1).2); unfold care; split; simpa using h
  rename_i k o; have o := on_core (Option.filter_eq_some_iff.1 o).1; obtain ⟨k', o', z⟩ := h.1.2.2.2.2.2.2; cases o.symm.trans o'
  have : k.attended (clk c r.1) (E.sys.rid q) = false := by simp [St.attended, z]
  rw [this]; dsimp only; split <;> try contradiction
  · simpa using h
  · simpa using h
  · split; rotate_left; exact ⟨h.1, h.2.1, h.2.2.1, by rw [all_append, h.2.2.2]; dsimp only; split <;> rfl⟩
    refine ⟨h.1, h.2.1, fun x m => ?_, by rw [all_append, h.2.2.2]; rfl⟩
    obtain ⟨y, v, rfl⟩ := mem_map.1 m; split; exact ⟨q, u q mem_cons_self, rfl⟩; exact h.2.2.1 y v
theorem tend_soft (i : Idle s) {k} (z : k.armed = []) : Soft s (tend c s k) := by
  obtain ⟨a, b, d, e, f, g, -⟩ := i; unfold tend; dsimp only; rw [a, b, d, e]; simp only [filter_nil]; generalize hs : State.mk .. = u
  have iu : Idle u := by subst hs; exact ⟨rfl, rfl, rfl, rfl, f, g, k, rfl, z⟩
  have h0 : Soft s (u, []) := ⟨iu, by subst hs; simp only [State.bare, a, b, d, e], fun q m => by subst hs; exact ⟨q, (mem_filter.1 m).1, rfl⟩, rfl⟩
  have h1 := h0.then (f := (side c · none)) (side_soft iu)
  have h2 := h1.then (f := fun s => each s.held s (fire c)) (by rw [h1.1.1]; exact .nil h1.1 rfl)
  have h3 := h2.then (f := fun s => each s.pend s (care c)) (cares_soft h2.1); exact h3.then (f := bal c) (.nil h3.1 rfl)
/-- until the user speaks, peers, devices, provers and timers get nothing but sync, side talk and screens; only View, files and clocks change -/
theorem idle_step {i} (h : Idle s) (p : In.peer i = true) : Soft s (step c s i) := by
  have h0 : Soft s (wakeUp c s, []) := by
    unfold wakeUp; split; rotate_left; exact ⟨h, rfl, fun q m => ⟨q, m, rfl⟩, rfl⟩
    obtain ⟨a, b, d, e, f, g, k, o, -⟩ := h; refine ⟨⟨rfl, rfl, d, rfl, rfl, rfl, _, congrArg (Option.map _) o, by split <;> rfl⟩, by simp only [State.bare, a, b, e, f, g], fun q m => ?_, rfl⟩
    obtain ⟨y, v, rfl⟩ := mem_map.1 m; exact ⟨y, v, by unfold shut; split <;> rfl⟩
  have h1 := h0.then (f := (act c · i)) <| by
    have j := h0.1; dsimp only at j ⊢; generalize wakeUp c s = u at j; obtain ⟨k, o, z⟩ := j.2.2.2.2.2.2
    cases i <;> try cases p
    · have hf (f) : u.asked.filter f = u.asked := by rw [j.2.1]; rfl
      have hc (x) : u.asked.contains x = false := by rw [j.2.1]; rfl
      simp only [act, hf, hc, Bool.not_false, ite_true]; split; rotate_left; exact .nil j rfl
      rename_i f; have m := mem_of_find?_eq_some f; split; exact .nil j rfl
      generalize (if E.rounds _ then _ else _) = rd; split; rotate_left; (split; exact upd_soft j m (by rfl) rfl; exact .nil j rfl)
      refine Soft.then (upd_soft j m (by rfl) rfl) ?_; dsimp only; split; rotate_left; exact .nil (by exact j) rfl
      exact form_soft (by exact j) (mem_map.2 ⟨_, m, if_pos rfl⟩) rfl
    all_goals simp only [act, j.1, j.2.1, lookup_nil, Option.filter_none]
    · split; exact .nil j rfl; exact .nil j (by simp only [bal, show u.core = some k from o]; rfl)
    · split; exact .nil j rfl
      rename_i e; obtain ⟨y, a, e⟩ := Option.bind_eq_some_iff.1 e; cases o.symm.trans (Option.filter_eq_some_iff.1 a).1
      exact (Soft.nil j (by split <;> rfl)).then (tend_soft j ((adopt_eq e).2.2.2.trans z))
    · exact .nil j rfl
    · split; exact .nil j rfl; exact side_soft j
    · rw [← j.1, ← j.2.1]; split; exact ⟨j, rfl, fun q m => ⟨q, m, rfl⟩, rfl⟩
      rename_i e; obtain ⟨y, a, e⟩ := Option.bind_eq_some_iff.1 e; cases o.symm.trans (Option.filter_eq_some_iff.1 a).1; obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
      have := fun a b => tend_soft (c := c) (s := { u with synced := a, top := b }) j ((adopt_eq e).2.2.2.trans z); refine Soft.then (s := u) (this _ _) (.nil (this _ _).1 ?_); rfl
    · exact .nil j rfl
    · exact .nil j rfl
  refine h1.then (f := fun s => if c.now < s.beat then _ else _) ?_; split; exact .nil h1.1 rfl; exact ⟨h1.1, rfl, fun q m => ⟨q, m, rfl⟩, rfl⟩
/-- what a disk gives at boot: View, files, top -/
theorem keys_bare (n : s.core = none) (f g k) : (keys { s with load := f } k).1.bare = (keys { s with load := g } k).1.bare := by simp only [keys, n]; rfl
/-- LOAD = RESTORE: two idle hosts at one tip, adopted at one clock, are the same state but for files, side state and clocks -/
theorem load_restore {T a b} (tr : Truth (S := E.sys) T) (x : s.core = some a) (y : t.core = some b) (r : Reach T a []) (r' : Reach T b []) (k : a.k = b.k) (e : a.v.tip = b.v.tip)
    (u : a.time ≠ 0) (v : b.time ≠ 0) (g : a.got = b.got) (h : s.bare = t.bare) : s = { t with pend := s.pend, x := s.x, seen := s.seen, top := s.top, beat := s.beat, synced := s.synced } := by
  cases load_eq_restore tr r r' k e u v g; cases s; cases t; simp only [State.bare, State.mk.injEq] at *; simp [*]
/-- files of other acts that are not owed and lock no held note change no plan: the refusals of a loaded host are locks and doubt -/
theorem pay_free {k x} (h : ∀ q ∈ s.pend, q.aid ≠ E.aid x ∧ owed s k x q = false ∧ ∀ e ∈ k.v.held, meets 0 [e] q = false) {ins co q}
    (p : .planned x ins co q ∈ (pay c { s with pend := [] } k x).2) (n : s.file q.rid = none) (n' : ∀ y ∈ s.pend, E.txid y.plan ≠ E.txid q.plan) : .planned x ins co q ∈ (pay c s k x).2 := by
  have np {u : State E} {y} : Out.planned x ins co q ∉ (poll c u y).2 := by unfold poll; split; nofun; dsimp only; generalize take _ _ = l; split <;> simp
  have hp : ∀ sure rd, k.pick (clk c s) (s.pend.filter fun q => q.aid = E.aid x || if k.v.void q then owed s k x q && !(askOf c s k x).sure else !loose s k q) { askOf c s k x with sure } rd = k.pick (clk c s) [] (askOf c { s with pend := [] } k x) rd := fun sure rd => by
    have l : (s.pend.filter fun q => q.aid = E.aid x || if k.v.void q then owed s k x q && !(askOf c s k x).sure else !loose s k q).filter k.v.lapsed = [] := filter_eq_nil_iff.2 fun q m => by
      have m := mem_filter.1 m; have := m.2; have := h q m.1; cases hv : k.v.void q <;> simp_all [View.lapsed]
    have v : k.v.pick (s.pend.filter fun q => q.aid = E.aid x || if k.v.void q then owed s k x q && !(askOf c s k x).sure else !loose s k q) { askOf c s k x with sure } = k.v.pick [] (askOf c { s with pend := [] } k x) := by
      have ag : (s.pend.any fun q => q.aid = E.aid x && !k.v.void q) = false := any_eq_false.2 fun q m => by simp [h q m]
      suffices e : (k.v.pick (s.pend.filter fun q => q.aid = E.aid x || if k.v.void q then owed s k x q && !(askOf c s k x).sure else !loose s k q) { askOf c s k x with sure }).1 = (k.v.pick [] (askOf c { s with pend := [] } k x)).1 by
        have ky : (askOf c s k x).key = (askOf c { s with pend := [] } k x).key := funext fun e => by
          simp only [askOf]; rw [any_eq_false.2 fun q m => by simp [h q m], filter_congr (q := fun e => E.ok x k.v.chain.length e.x e.born) fun e m => by
            rw [all_eq_true.2 fun q u => by simp [(h q u).2.2 e m], Bool.and_true]]; simp
        simp only [View.pick, l, filter_nil, ky] at e ⊢; rw [e]; rfl
      simp only [View.pick, askOf, ag, any_nil, filter_nil]; by_cases ea : E.again x = true <;> simp only [ea, View.free, filter_filter, Bool.and_false, Bool.or_false, ite_true, Bool.false_eq_true, ite_false] <;> refine filter_congr fun e m => ?_
      · rw [any_eq_false.2 fun q u => by simp [(h q (mem_filter.1 u).1).2.2 e m]]; simp
      · rw [all_eq_true.2 fun q u => by simp [(h q u).2.2 e m], all_eq_true.2 fun q u => by simpa [meets] using (h q (mem_filter.1 u).1).2.2 e m]; simp
    simp only [St.pick, v, l, filter_nil, all_nil, Bool.or_true]
  unfold pay at p ⊢; dsimp only at p ⊢; erw [hp (askOf c s k x).sure]; simp only [filter_nil, all_nil, Bool.or_true] at p
  cases z : k.pick (clk c s) [] _ _ <;> erw [z] at p <;> simp only [Option.filter_some, Option.filter_none, ite_true] at p
  · erw [apply_ite Prod.snd, apply_ite (Out.planned x ins co q ∈ ·)] at p; simp at p
  rw [Option.filter_some, if_pos (by rw [all_eq_true.2 fun q m => by simp [h q m]]; simp)]; dsimp only
  split at p; simp at p
  rename_i y e; have e := (Option.filter_eq_some_iff.1 e).1; split at p; rotate_left; simp at p
  rename_i ok; simp only [R.then, mem_append, np, or_false, mem_cons, reduceCtorEq, false_or, not_mem_nil] at p; cases p
  erw [e]; simp only [Option.filter_some, n, Option.isNone_none, all_eq_true.2 fun y m => decide_eq_true (n' y m), Bool.and_self, ite_true]; rw [if_pos]; simp [R.then]
  refine .trans ?_ ok; simp only [R.then, poll, State.on, clk]; generalize Option.filter _ _ = o; cases o <;> rfl
end LedgerRules.ConsentProgram
