import WalletProgram.ShellAdapter
import HostLayer.StateIsCache
/-! What a step does to the part of the state that decides whether the host shows. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
variable {E : Env} {c : Ctx E} {s t : State E}
structure Zs (E : Env) where (kv : Option (E.K × View E.sys × Nat × Nat)) (ok top seen : Nat) (synced : Bool) (load : E.K → Option (Disk E)) (srv : String)
def State.z (s : State E) : Zs E := ⟨s.core.map fun k => (k.k, k.v, k.time, k.got), s.ok, s.top, s.seen, s.synced, s.load, s.srv⟩
def Zs.on (z : Zs E) (n : Nat) : Prop := ∃ k ∈ z.kv, k.2.2.1 ≠ 0 ∧ clock n z.ok ≤ k.2.2.2 + 900 ∧ k.2.1.young (clock n z.ok) = true ∧ z.synced = true ∧ E.known (k.2.1.chain.length + 1) = true
theorem on_corz {k} (h : s.on c = some k) : s.core = some k := (Option.filter_eq_some_iff.1 h).1
theorem on_iff : s.z.on (c.now / 1000) ↔ ∃ k, s.on c = some k := by
  simp only [Zs.on, State.z, State.on, St.fresh, clk]; cases s.core <;> simp [Option.filter_eq_some_iff, and_assoc]
  intros; exact decide_eq_true_iff.symm
def Calm (n : Nat) (z : Zs E) : Out E → Prop | .sync .. => False | .bal _ (some v) _ => z.on n ∧ ∃ k ∈ z.kv, k.2.1 = v | _ => True
def Mu (c : Ctx E) (z : Zs E) (r : R E) : Prop := r.1.z = z ∧ ∀ o ∈ r.2, Calm (c.now / 1000) z o
theorem Mu.then {z r f} (a : Mu c z r) (b : ∀ t : State E, Mu c t.z (f t)) : Mu c z (r.then f) := ⟨(b _).1.trans a.1, fun o m => (mem_append.1 m).elim (a.2 o) (a.1 ▸ (b _).2 o)⟩
theorem Mu.each {α} {f : α → State E → R E} (h : ∀ a t, Mu c t.z (f a t)) (l) : Mu c s.z (each l s f) := by
  unfold LedgerRules.ConsentProgram.each; have : Mu c s.z (s, []) := ⟨rfl, nofun⟩; generalize ((s, []) : R E) = r at this
  induction l generalizing r with | nil => exact this | cons a l i => exact i _ (this.then (h a))
theorem Mu.to {r z y} (h : Mu c y r) (e : y = z) : Mu c z r := e ▸ h
theorem calm_map {α n} {z : Zs E} {l : List α} {f : α → Out E} (h : ∀ a, Calm n z (f a)) : ∀ o ∈ l.map f, Calm n z o := fun _ m => let ⟨a, _, e⟩ := mem_map.1 m; e ▸ h a
macro "mu" : tactic => `(tactic| first | exact ⟨rfl, forall_mem_nil _⟩ | exact ⟨rfl, forall_mem_singleton.2 trivial⟩ | exact ⟨rfl, forall_mem_cons.2 ⟨trivial, forall_mem_singleton.2 trivial⟩⟩ | exact ⟨rfl, calm_map fun _ => trivial⟩)
theorem form_mu {q fee n} : Mu c s.z (form c s q fee n) := by
  unfold form; split; mu
  rename_i k o; dsimp only; split; mu
  rename_i m k' e; obtain ⟨-, -, -, -, rfl⟩ := out_eq (made_eq (Option.filter_eq_some_iff.1 e).1).1
  split <;> refine ⟨by simp only [State.z, arm, State.upd, on_corz o]; rfl, ?_⟩; simp [Calm, arm]; cases q.deleg <;> simp [Calm]
theorem poll_mu {q} : Mu c s.z (poll c s q) := by
  unfold poll; split; mu
  refine ⟨rfl, ?_⟩; dsimp only; generalize take _ _ = l; split; simp [Calm]; exact calm_map fun _ => trivial
theorem care_mu {q} : Mu c s.z (care c q s) := by
  unfold care; split; mu
  dsimp only; repeat' split
  all_goals first | exact form_mu | exact poll_mu | exact .then (by mu) fun _ => form_mu | mu
theorem fire_mu {h} : Mu c s.z (fire c h s) := by
  unfold fire; repeat' (first | split | dsimp only)
  all_goals first | exact form_mu.to rfl | mu
theorem side_mu {m} : Mu c s.z (side c s m) := by unfold side; split <;> mu
theorem bal_mu : Mu c s.z (bal c s) := ⟨rfl, fun o m => by
  cases mem_singleton.1 m; cases e : s.on c; trivial; exact ⟨on_iff.2 ⟨_, e⟩, _, Option.mem_map_of_mem _ (on_corz e), rfl⟩⟩
theorem tend_mu {k} : Mu c ({ s with core := some k } : State E).z (tend c s k) := by
  unfold tend; refine Mu.then (Mu.then (Mu.then (side_mu.to rfl) fun _ => ?_) fun _ => ?_) fun _ => bal_mu
  exact .each (fun _ _ => fire_mu) _; exact .each (fun _ _ => care_mu) _
theorem go_mu {k q} (o : s.core = some k) : Mu c s.z (go c s k q) := by
  unfold go; dsimp only; split <;> first | refine form_mu.to ?_ | refine poll_mu.to ?_
  all_goals simp only [State.z, State.upd, o]; rfl
theorem pay_mu {k x} (o : s.core = some k) : Mu c s.z (pay c s k x) := by
  unfold pay; repeat' (first | split | dsimp only)
  all_goals first | exact .then ⟨by simp only [State.z, o]; rfl, by simp [Calm]⟩ fun _ => poll_mu | mu
theorem elim_mu {α z} {o : Option α} {a f} (x : Mu c z a) (y : ∀ u, Mu c z (f u)) : Mu c z (o.elim a f) := by cases o; exact x; exact y _
theorem made_mu {j w k} : Mu c s.z (act c s (.made j w k)) := by simp only [act]; split; rotate_left; mu; cases s.file _ <;> exact elim_mu (by mu) fun _ => by mu
def In.soft : In E → Bool | .tip _ | .blocks .. => E.stream | .feed .. | .card .. | .user (.server _) | .user .rescan => false | _ => true
/-- a soft input moves nothing but her word -/
theorem act_mu {i} (l : In.soft i = true) : Mu c s.z (act c s i) ∨ Mu c { s.z with ok := c.now / 1000 } (act c s i) := by
  cases i <;> try cases l
  case user u =>
    cases u <;> (try cases l) <;> simp only [act, user] <;> repeat' (first | split | dsimp only)
    all_goals first | exact .inr (Mu.then (.each (s := { s with ok := _ }) (fun _ _ => care_mu) _) fun _ => bal_mu) | left
    all_goals first | exact side_mu | exact bal_mu | exact go_mu (on_corz ‹_›) | exact pay_mu (on_corz ‹_›) | contradiction | mu | skip
    all_goals first | exact elim_mu (pay_mu (on_corz ‹_›)) fun _ => go_mu (on_corz ‹_›) | exact elim_mu ⟨rfl, nofun⟩ fun _ => go_mu (on_corz ‹_›) | exact elim_mu ⟨rfl, nofun⟩ fun _ => pay_mu (on_corz ‹_›) | skip
    · rename_i i; cases s.file i <;> mu
    · refine ⟨rfl, fun x m => ?_⟩; obtain ⟨_, -, m⟩ := mem_flatMap.1 m; obtain ⟨_, -, rfl⟩ := mem_map.1 m; trivial
  all_goals left
  case tip => simp only [In.soft] at l; simp only [act, l, true_or, ite_true]; mu
  case blocks => simp only [In.soft] at l; simp only [act]; split; mu; rename_i e; simp [l, Option.bind_eq_some_iff, Option.filter_eq_some_iff] at e
  case wake => exact .each (fun _ _ => fire_mu) _
  case made => exact made_mu
  all_goals simp only [act, toAll]; repeat' (first | split | dsimp only)
  all_goals first | exact side_mu | exact poll_mu.to rfl | mu | exact Mu.then (by mu) fun _ => by first | exact form_mu | mu | (split; exact form_mu; mu)
def Zs.keyed (z : Zs E) (k : E.K) : Zs E := let d := z.load k; let b := boot (S := E.sys) k (d.map (·.1))
  { z with kv := (k, b.v, 0, 0), load := fun _ => none, top := if E.stream then max b.v.ids.size ((d.map (·.2.2)).getD 0) else 0 }
def Keys (c : Ctx E) (s : State E) (r : R E) : Prop := Mu c s.z r ∨ ∃ k l, s.core = none ∧ r.1.z = s.z.keyed k ∧ r.2 = l ++ [s.sync (boot (S := E.sys) k ((s.load k).map (·.1)))] ∧ ∀ o ∈ l, ∃ x, o = .roster x
theorem keys_mu {k} : Keys c s (keys s k) := by unfold keys; split; left; mu; exact .inr ⟨k, [], by simp_all, rfl, rfl, nofun⟩
theorem card_mu {m d} : Keys c s (act c s (.card m d)) := by
  simp only [act]; split; left; mu; split
  · split; left; mu; cases Option.filter _ _; left; mu; exact keys_mu (s := { s with cards := _ })
  split; left; mu; rename_i en o _; cases o; left; mu
  rcases keys_mu (c := c) (s := { s with en, cards := (m, d) :: s.cards }) (k := E.keysR ‹_›) with a | ⟨k, l, a, b, e, f⟩
  · exact .inl ⟨a.1, fun o u => (mem_append.1 u).elim (fun u => mem_singleton.1 u ▸ trivial) (a.2 o)⟩
  · exact .inr ⟨k, _ :: l, a, b, congrArg (_ :: ·) e, fun o u => (mem_cons.1 u).elim (⟨_, ·⟩) (f o)⟩
theorem stale_on {k} (o : s.core = some k) (a : k.time ≠ 0) (b : s.synced = true) (d : E.known (k.v.chain.length + 1) = true) (y : k.v.young 0 = true) : (act c s (.user (.go .oldTip k.v.tip))).1.z.on (c.now / 1000) := by
  cases e : s.on c with
  | some j => simp only [act, user, e]; exact on_iff.2 ⟨_, e⟩
  | none =>
    simp only [act, user, e, o, Option.filter_some]; rw [if_pos (by simp [a, b])]; simp only [d, Bool.not_true, Bool.false_eq_true, ite_false, decide_true, ite_true]
    rw [(Mu.then (.each (fun _ _ => care_mu) _) fun _ => bal_mu).1]
    have : clock (c.now / 1000) (c.now / 1000) = 0 := by unfold clock; split <;> omega
    exact ⟨_, rfl, a, by simp only [State.z, this]; omega, by simpa only [State.z, this] using y, b, d⟩
def Zs.fed (z : Zs E) (k : E.K × View E.sys × Nat × Nat) (n f : Nat) (h : E.Hx) (B : E.B) (last : Bool) : Zs E := let v := (k.2.1.cut f).push k.1 (hdOf h) B
  { z with kv := (k.1, v, (hdOf h).time, if k.2.2.1 ≠ 0 ∧ (k.2.1.cut f).ids.size < z.top then k.2.2.2 else n), synced := last && z.top ≤ v.ids.size, top := max z.top v.ids.size }
theorem feed_mu {f h b z} (st : E.stream = true) : (Mu c { s.z with synced := false } (act c s (.feed f h b z)) ∧ ∀ k ∈ s.z.kv, E.work c.a h = true → (hdOf h).par = (k.2.1.cut f).tip → E.read h b (k.2.1.cut f).chain = none) ∨
    ∃ k ∈ s.z.kv, E.work c.a h = true ∧ (hdOf h).par = (k.2.1.cut f).tip ∧ ∃ B, Mu c (s.z.fed k (c.now / 1000) f h B z) (act c s (.feed f h b z)) := by
  simp only [act]; split
  · rename_i e; refine .inl ⟨by mu, fun k m w p => ?_⟩; obtain ⟨j, o, rfl⟩ := Option.map_eq_some_iff.1 m
    cases r : E.read h b (j.v.cut f).chain; rfl; simp [o, st, w, r, St.feed, St.adopt, View.take, p, Option.filter_some] at e
  · rename_i k e; simp only [Option.bind_eq_some_iff, Option.filter_eq_some_iff, Bool.and_eq_true] at e; obtain ⟨j, ⟨o, -, w⟩, B, r, e⟩ := e
    simp only [St.feed, St.adopt, foldlM_cons, foldlM_nil, View.take, Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some] at e
    obtain ⟨_, ⟨_, ⟨p, _, rfl, rfl⟩, rfl⟩, rfl⟩ := e
    exact .inr ⟨_, Option.mem_map_of_mem _ o, w, p, _, (tend_mu.then fun _ => by mu).to rfl⟩
/-- step = act on the woken state, and a timer -/
theorem step_z (n : s.seen ≤ c.now) (i) : ∃ (t : State E) (o : Nat), t.z = { s.z with seen := c.now, ok := o } ∧ (s.seen = c.now → o = s.ok) ∧ (step c s i).1.z = (act c t i).1.z ∧
    ∃ l, (step c s i).2 = (act c t i).2 ++ l ∧ ∀ y ∈ l, ∃ u, y = .timer u := by
  unfold step; generalize e : (if c.now < s.seen ∨ s.seen + E.gap < c.now then _ else _ : State E) = t; refine ⟨t, t.ok, ?_, fun a => ?_, ?_, _, rfl, ?_⟩
  · subst e; split; simp only [State.z, if_neg (Nat.not_lt.2 n), Option.map_map]; rfl; rfl
  · subst e; rw [if_neg (by omega)]
  · unfold R.then; dsimp only; split <;> rfl
  · dsimp only; split <;> simp
end LedgerRules.ConsentProgram
