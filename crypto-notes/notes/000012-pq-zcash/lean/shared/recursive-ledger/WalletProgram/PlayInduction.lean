import WalletProgram.WorldInvariants
/-! Induction over plays, cut into primitive changes of the world. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N}
/-- what the safety games read of a host -/
structure HE (P : Prog N) where
  (own : Nat) (grp : Option Nat) (born upto : Nat) (st : P.St) (know : List (Nat × N.I)) (armed : List (Nat × Option N.I × Bool × List Nat)) (last : Nat) (got ok : Option Nat)
  (heard : List N.Hdr) (gots : List (N.I × Nat)) (shown : Option (N.I × Nat × List N.I × List (Nat × Fate))) (stop : List Nat) (sig : List (N.I × Nat)) (nay : List N.I) (mix : Bool)
def Arm.e (a : Arm N) := (a.id, a.tx, a.again, a.ms)
def Host.e (h : Host P) : HE P := ⟨h.own, h.grp, h.born, h.upto, h.st, h.ln.know, h.armed.map (·.e), h.last, h.got, h.ok, h.heard, h.gots, h.shown, h.ln.stop, h.ln.sig, h.ln.nay, h.ln.mix⟩
def Rec.e (r : Rec P) : Rec P := { r with back := false }
def Rec.le (r r' : Rec P) : Prop := { r'.e with scr := r.scr, ans := r.ans, no := r.no, round := r.round } = r.e ∧ (r.ans ≠ none → r'.e = r.e)
theorem Rec.le.refl (r : Rec P) : r.le r := ⟨rfl, fun _ => rfl⟩
theorem Rec.le.trans {a b c : Rec P} (x : a.le b) (y : b.le c) : a.le c := by
  refine ⟨?_, fun n => (y.2 (by rw [show b.ans = a.ans from congrArg (·.ans) (x.2 n)]; exact n)).trans (x.2 n)⟩
  rw [← x.1, ← y.1]
structure Le (w v : World P) : Prop where
  now : w.now ≤ v.now
  chains : w.chains <+: v.chains
  snaps : w.snaps ⊆ v.snaps
  acts : w.acts <+: v.acts
  recs : ∀ (k : Nat) r, w.recs[k]? = some r → ∃ r', v.recs[k]? = some r' ∧ r.le r'
theorem Le.refl (w : World P) : Le w w := ⟨Nat.le_refl _, prefix_rfl, fun _ => id, prefix_rfl, fun _ r h => ⟨r, h, .refl r⟩⟩
theorem Le.trans {a b c : World P} (x : Le a b) (y : Le b c) : Le a c := ⟨Nat.le_trans x.now y.now, x.chains.trans y.chains, x.snaps.trans y.snaps, x.acts.trans y.acts,
  fun k r h => let ⟨s, u, v⟩ := x.recs k r h; let ⟨t, u', v'⟩ := y.recs k s u; ⟨t, u', v.trans v'⟩⟩
theorem Le.mem {w v : World P} (x : Le w v) {r} (m : r ∈ w.recs) : ∃ r' ∈ v.recs, r.le r' := let ⟨k, h⟩ := mem_iff_getElem?.1 m; let ⟨s, a, b⟩ := x.recs k r h; ⟨s, mem_of_getElem? a, b⟩
theorem recs_app {a l : List (Rec P)} : ∀ (k : Nat) r, a[k]? = some r → ∃ r', (a ++ l)[k]? = some r' ∧ r.le r' := fun k r h => ⟨r, by rw [getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h], .refl r⟩
/-- changes that no safety game reads -/
structure Soft (U : Univ P) (E : Env N) (w v : World P) : Prop where
  le : Le w v
  st : St U E w v
  same : v.chains = w.chains ∧ v.best = w.best ∧ v.snaps = w.snaps ∧ v.files = w.files ∧ v.dead = w.dead
  hosts : ∀ h ∈ v.hosts, ∃ g ∈ w.hosts ++ w.snaps, g.e = h.e
  vault : v.vault ⊆ w.vault
  recs : ∃ l, v.recs.map (·.e) = w.recs.map (·.e) ++ l ∧ ∀ r ∈ l, r.lie = true ∧ r.use = false ∧ r.ans = none ∧ r.scr = none
  alarm : ∀ g ∈ v.alarm, g ∈ w.alarm ∨ g = .live
  lv : .live ∈ v.alarm → .live ∈ w.alarm ∨ Play U E v ∧ v.hosts.all (liveOk E v) = false
variable (U : Univ P) (E : Env N)
structure Univ.Inp (v : World P) : Prop where
  gen : U.word N.gen
  rq : ∀ r ∈ v.recs, ∀ p ∈ r.who, U.rq p r.q
  act : ∀ i, ∀ a ∈ v.acts[i]?, U.act i a
  st : ∀ h ∈ v.snaps, U.st h.st ∧ ∀ t c s a b x, (t, c, Tok.net s a b x) ∈ h.ln.pub → U.msg x
theorem Univ.Inp.le {U : Univ P} {w v} (h : U.Inp v) (x : Le w v) : U.Inp w := ⟨h.gen, fun r m p u => by
  obtain ⟨s, a, b⟩ := x.mem m; have := h.rq s a p (by rw [show s.who = r.who from congrArg (·.who) b.1]; exact u); rwa [show s.q = r.q from congrArg (·.q) b.1] at this,
  fun i a u => h.act i a (by obtain ⟨l, e⟩ := x.acts; rw [← e, getElem?_append_left (List.getElem?_eq_some_iff.1 u).1]; exact u), fun s m => h.st s (x.snaps m)⟩
/-- what the world guarantees of an input -/
def Pre (w : World P) (h : Host P) : In N P.Msg P.Req P.Rep → Prop
  | .act id a _ _ => w.acts[id]? = some a ∧ (a.src.all fun s => (h.accs E w).any (N.avk ·.1 == s)) = true ∧ h.shown.isSome = true ∧
      ∀ m ∈ mined ((w.chain (P.tip h.st)).getD []), w.asked id m = false
  | .rep m q a => (∃ r ∈ w.recs, r.q = q ∧ r.ans = some a ∧ r.who = h.who E m) ∨ h.grp.isSome = true ∧ h.who E m = none ∧ a.all (sigOk E w ·.2) = true
  | .net _ hs pf _ => heardOk w hs pf = true
  | _ => True
variable {E}
theorem ring_def (w : World P) (g ok) : w.ring g ok = { w with alarm := (if ok then [] else [g]) ++ w.alarm } := by cases ok <;> rfl
/-- the frame of outputs and steps of host i -/
structure Fm (E : Env N) (i : Nat) (w v : World P) : Prop where
  same : v.now = w.now ∧ v.chains = w.chains ∧ v.best = w.best ∧ v.acts = w.acts
  snaps : w.snaps ⊆ v.snaps
  og : v.hosts.map (fun h => (h.own, h.grp)) = w.hosts.map fun h => (h.own, h.grp)
  recs : ∃ l, v.recs = w.recs ++ l ∧ ∀ r ∈ l, (r.h = i ∧ (r.use = true → r.id < w.acts.length)) ∧ ∃ h ∈ w.hosts[i]?, r.who = h.who E r.m
theorem who_og {w v : World P} (e : v.hosts.map (fun h => (h.own, h.grp)) = w.hosts.map fun h => (h.own, h.grp)) {i : Nat} {h} (a : v.hosts[i]? = some h) : ∃ g ∈ w.hosts[i]?, g.who E = h.who E := by
  have := congrArg (·[i]?) e; simp only [getElem?_map, a, Option.map_some] at this; obtain ⟨g, x, y⟩ := Option.map_eq_some_iff.1 this.symm
  simp only [Prod.mk.injEq] at y; exact ⟨g, x, by unfold Host.who Host.g; rw [y.1, y.2]⟩
theorem Fm.refl {i} (w : World P) : Fm E i w w := ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => id, rfl, [], by simp, nofun⟩
theorem Fm.trans {i} {a b c : World P} (x : Fm E i a b) (y : Fm E i b c) : Fm E i a c := by
  obtain ⟨l, e, p⟩ := x.recs; obtain ⟨l', e', p'⟩ := y.recs
  refine ⟨by simp [y.same, x.same], x.snaps.trans y.snaps, y.og.trans x.og, l ++ l', by simp [e', e], fun r m => (mem_append.1 m).elim (p r) fun m => ?_⟩
  obtain ⟨u, h, v, z⟩ := p' r m; obtain ⟨g, s, t⟩ := who_og (E := E) x.og v; exact ⟨x.same.2.2.2 ▸ u, g, s, t ▸ z⟩
theorem Fm.le {i} {a b : World P} (x : Fm E i a b) : Le a b := let ⟨_, e, _⟩ := x.recs; ⟨Nat.le_of_eq x.same.1.symm, x.same.2.1 ▸ prefix_rfl, x.snaps, x.same.2.2.2 ▸ prefix_rfl, e ▸ recs_app⟩
theorem map_modify' {α β} {g : α → β} {f : α → α} (h : ∀ a, g (f a) = g a) (l : List α) (i) : (l.modify i f).map g = l.map g := by
  apply ext_getElem?; intro j; simp only [getElem?_map, getElem?_modify]; cases l[j]? <;> simp; split <;> simp [h]
theorem Fm.of {i} {a b : World P} (x : Fm E i a b) (c : World P) (h : c.now = b.now ∧ c.chains = b.chains ∧ c.best = b.best ∧ c.acts = b.acts := by exact ⟨rfl, rfl, rfl, rfl⟩) (s : b.snaps ⊆ c.snaps := by exact fun _ => id)
    (o : c.hosts.map (fun h => (h.own, h.grp)) = b.hosts.map fun h => (h.own, h.grp) := by rfl) (r : c.recs = b.recs := by rfl) : Fm E i a c := x.trans ⟨h, s, o, [], by simp [r], nofun⟩
theorem Fm.ring {i g ok} {a b : World P} (x : Fm E i a b) : Fm E i a (b.ring g ok) := by rw [ring_def]; exact x.of _
theorem Fm.at {i f} {a b : World P} (x : Fm E i a b) (h : ∀ y, ((f y).own, (f y).grp) = (y.own, y.grp) := by exact fun _ => rfl) : Fm E i a (b.at i f) := x.of _ (o := map_modify' h ..)
theorem Fm.rec' {i} {a b : World P} (x : Fm E i a b) {r h} (u : a.hosts[i]? = some h) (v : (r.h = i ∧ (r.use = true → r.id < a.acts.length)) ∧ r.who = h.who E r.m) : Fm E i a { b with recs := b.recs ++ [r] } :=
  let ⟨l, e, p⟩ := x.recs; ⟨x.same, x.snaps, x.og, l ++ [r], by simp [e], fun s m => (mem_append.1 m).elim (p s) fun m => mem_singleton.1 m ▸ ⟨v.1, h, u, v.2⟩⟩
macro "rings" : tactic => `(tactic| repeat first | exact Fm.refl _ | refine Fm.ring ?_ | refine Fm.at ?_)
theorem emit_fm (i co) (w : World P) (o) : Fm E i w (emit E i co w o) := by
  unfold emit; split; exact .refl w
  rename_i h a; cases o <;> dsimp only
  case ask => unfold onAsk; refine Fm.rec' ?_ a ⟨⟨rfl, fun u => ?_⟩, rfl⟩; (split; refine Fm.at ?_; all_goals rings)
              dsimp only at u; split at u; rotate_left; cases u
              rename_i z; simp only [Option.ite_none_left_eq_some, Option.bind_eq_some_iff] at z; obtain ⟨-, _, -, z⟩ := z; exact (List.getElem?_eq_some_iff.1 z).1
  case get => exact (Fm.refl w).at fun _ => by split <;> rfl
  case send => unfold onSend; refine Fm.at (Fm.of (b := World.ring ..) ?_ _); rings
  case «show» => unfold onShow; refine Fm.at (Fm.of (b := World.ring ..) ?_ _); rings
  case keep => exact (Fm.refl w).ring.of _
  all_goals rings
theorem emits_fm (i co) : ∀ (os : List _) (w : World P), Fm E i w (os.foldl (emit E i co) w) | [], w => .refl w | o :: os, w => (emit_fm i co w o).trans (emits_fm i co os _)
theorem close_fm {i co old tok os} {w : World P} {h g : Host P} (a : w.hosts[i]? = some g) (e : (h.own, h.grp) = (g.own, g.grp)) : Fm E i w (close E w i co h old tok os) := by
  unfold close; refine (((Fm.refl w).ring.ring.of _ (o := ?_)).trans (emits_fm ..)).of _ (s := subset_append_left ..); simp only [ring_def]
  apply ext_getElem?; intro j; simp only [getElem?_map, getElem?_set]; split; rotate_left; rfl
  subst j; rw [a, if_pos (List.getElem?_eq_some_iff.1 a).1, Option.map_some, Option.map_some, ← e]
  generalize (@ite _ _ (_) (some Tok.start) tok) = tk; generalize (_ == old || _) = b; cases tk <;> cases b <;> rfl
theorem feed_fm (i co) (w : World P) (x) : Fm E i w (feed E i co w x) := by
  unfold feed; split; exact .refl w
  refine close_fm ‹_› ?_; dsimp only; split <;> split <;> rfl
attribute [local irreducible] close feed emit
variable (E) in
inductive Prim : World P → World P → Prop
  | soft {w v} : Soft U E w v → Prim w v
  | feed {w i co x h} : w.hosts[i]? = some h → Pre E w h x → U.word co → Prim w (feed E i co w x)
  | boot {w v i own grp born upto src adv ro on co} : move E w (.boot i own grp born upto src adv ro on co) = some v → Prim w v
  | answer {w k co no} : U.word co → Prim w (answer E w k co no)
  | mine {w c b t s} : c ∈ w.chains → U.blk c b t → N.ok c b t = some s → sigOk E w s = true → (∀ e ∈ w.chains, under (e.drop N.fin) c = true) →
      (weight w.best < weight (b :: c) ∨ under ((b :: c).drop N.fin) w.best = true) → Prim w (mine E w c b)
variable (E) in
def Who (w : World P) : Prop := ∀ r ∈ w.recs, (r.use = true → r.id < w.acts.length) ∧ (r.lie = false → r.back = false → ∃ h ∈ w.hosts[r.h]?, r.who = h.who E r.m)
variable {U} {w v : World P}
theorem recs_e (h : v.recs.map (·.e) = w.recs.map (·.e)) : ∀ (k : Nat) r, w.recs[k]? = some r → ∃ r', v.recs[k]? = some r' ∧ r.le r' := fun k r a => by
  have := congrArg (·[k]?) h; simp only [getElem?_map, a, Option.map_some] at this; obtain ⟨s, x, y⟩ := Option.map_eq_some_iff.1 this; exact ⟨s, x, by rw [y]; rfl, fun _ => y⟩
theorem put_e {i h} : (put w i h).recs.map (·.e) = w.recs.map (·.e) := by simp only [put, map_map]; exact map_congr_left fun r _ => by simp only [Function.comp]; split <;> rfl
theorem put_at {i h} (l : i ≤ w.hosts.length) : (put w i h).hosts[i]? = some h ∧ (∀ g ∈ (put w i h).hosts, g = h ∨ g ∈ w.hosts) ∧ (Who E w → Who E (put w i h)) := by
  refine ⟨?_, fun g m => ?_, fun a r m => ?_⟩ <;> simp only [put] at *
  · split; simp [*]; simp [show i = w.hosts.length by omega]
  · split at m; exact (mem_or_eq_of_mem_set m).symm; simpa [or_comm] using m
  · obtain ⟨s, m', rfl⟩ := mem_map.1 m; split; exact ⟨(a s m').1, nofun⟩
    refine (a s m').imp_right fun z x y => ?_; obtain ⟨g, u, v⟩ := z x y; refine ⟨g, ?_, v⟩; have := (List.getElem?_eq_some_iff.1 u).1
    split; rw [getElem?_set_ne (by simp_all; omega)]; exact u; rw [getElem?_append_left this]; exact u
theorem answer_eq {k co no} : let v := answer E w k co no; (v.now = w.now ∧ v.chains = w.chains ∧ v.best = w.best ∧ v.snaps = w.snaps ∧ v.files = w.files ∧ v.dead = w.dead ∧ v.vault = w.vault ∧ v.acts = w.acts) ∧
    v.hosts.map (·.e) = w.hosts.map (·.e) ∧ (∀ g ∈ v.alarm, g ∈ w.alarm ∨ g = .keys ∨ g = .consent ∨ g = .hush) ∧ (v.recs = w.recs ∧ (∀ r ∈ w.recs[k]?, r.who ≠ none → r.ans ≠ none) ∨
      ∃ r s a n o, w.recs[k]? = some r ∧ r.ans = none ∧ v.recs = w.recs.set k { r with scr := s, ans := some a, no := n, round := o }) := by
  unfold answer; split; exact ⟨by simp, rfl, fun _ => .inl, .inl ⟨rfl, by simp [*]⟩⟩
  split; exact ⟨by simp, rfl, fun _ => .inl, .inl ⟨rfl, by rename_i r a _ z; simp only [a, Option.mem_def, Option.some.injEq]; rintro _ rfl; cases x : r.who <;> simp_all⟩⟩
  rename_i r a _ p b; extract_lets d y sd out use w0 w2 w1 hs v; obtain ⟨ok, ok', ok2, e⟩ : ∃ ok ok' ok2, w1 = ((w.ring .consent ok').ring .hush ok2).ring .keys ok := ⟨_, _, _, rfl⟩; clear_value w1; simp only [ring_def] at e; subst e
  refine ⟨by simp [v], ?_, fun g m => by cases ok <;> cases ok' <;> cases ok2 <;> simp [v] at m <;> grind, .inr ⟨r, _, _, _, _, a, by simpa using (Option.filter_eq_some_iff.1 b).2, rfl⟩⟩
  simp only [v, hs, map_map]; conv => rhs; rw [← zipIdx_map_fst 0 w.hosts, map_map]
  refine map_congr_left fun x _ => ?_; simp only [Function.comp]; split <;> simp only [Host.e, Host.reset, Host.arms, map_map, HE.mk.injEq, true_and, and_true] <;> refine map_congr_left fun a _ => ?_
  · rfl
  · simp only [Function.comp]; split <;> rfl
theorem og_e (h : v.hosts.map (·.e) = w.hosts.map (·.e)) : v.hosts.map (fun h => (h.own, h.grp)) = w.hosts.map fun h => (h.own, h.grp) := by
  have := congrArg (map fun h : HE P => (h.own, h.grp)) h; rw [map_map, map_map] at this; exact this
theorem answer_le {k co no} : Le w (answer E w k co no) := by
  obtain ⟨a, -, -, b⟩ := answer_eq (E := E) (w := w) (k := k) (co := co) (no := no)
  refine ⟨by simp [a], by simp [a], by simp [a], by simp [a], fun j r u => ?_⟩
  rcases b with ⟨b, -⟩ | ⟨s, _, _, _, _, x, y, b⟩ <;> rw [b]; exact ⟨r, u, .refl r⟩
  by_cases e : k = j
  · subst e; cases x.symm.trans u; exact ⟨_, getElem?_set_self (List.getElem?_eq_some_iff.1 u).1, rfl, (absurd y ·)⟩
  · exact ⟨r, by rw [getElem?_set_ne e]; exact u, .refl r⟩
theorem mine_e {c b} : let v := mine E w c b; (v.now = w.now ∧ v.chains = w.chains ++ [b :: c] ∧ v.best = (if weight w.best < weight (b :: c) then b :: c else w.best) ∧ v.snaps = w.snaps ∧ v.files = w.files ∧ v.dead = w.dead ∧
    v.vault = w.vault ∧ v.acts = w.acts ∧ v.recs = w.recs) ∧ v.hosts.map (·.e) = w.hosts.map (·.e) := by
  simp only [mine, ring_def, map_map, and_self, true_and]; refine map_congr_left fun x _ => ?_; simp only [Function.comp]
  split; rfl; split <;> simp only [Host.e, Host.quit, Host.arms, map_map, HE.mk.injEq, true_and, and_true] <;> refine map_congr_left fun a _ => ?_
  · rfl
  · simp only [Function.comp]; exact (apply_ite Arm.e ..).trans (ite_self _)
theorem boot_inv {i own grp born upto src adv ro on co} (h : move E w (.boot i own grp born upto src adv ro on co) = some v) : ∃ g old tok os, i ≤ w.hosts.length ∧ v = close E (put w i g) i co g old tok os := by
  simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some, grd, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, g, rfl⟩ := h; exact ⟨_, _, _, _, g.1.1, rfl⟩
theorem put_le {i h} : Le w (put w i h) := ⟨Nat.le_refl _, prefix_rfl, fun _ => id, prefix_rfl, recs_e put_e⟩
theorem Prim.le (p : Prim U E w v) : Le w v := by
  cases p with
  | soft a => exact a.le | feed => exact (feed_fm ..).le | answer => exact answer_le
  | boot h => obtain ⟨g, _, _, _, l, rfl⟩ := boot_inv h; exact put_le.trans (close_fm (h := g) (put_at (E := E) (h := g) l).1 rfl).le
  | mine => have a := (mine_e (E := E) (w := w) (c := ‹_›) (b := ‹_›)).1; exact ⟨by simp [a], by simp [a], by simp [a], by simp [a], by rw [a.2.2.2.2.2.2.2.2]; exact (Le.refl w).recs⟩
theorem Univ.Inp.rq' (h : U.Inp v) : RQ U v := fun r m => by obtain ⟨r, m', rfl⟩ := mem_map.1 m; exact h.rq r m'
theorem Prim.winv (p : Prim U E w v) (h : U.Inp v) (i : WInv U E w) : WInv U E v := by
  cases p with
  | soft a => exact (a.st h.rq').2.1 i | feed => exact (fr_feed.st h.rq').2.1 i | answer c => exact (st_answer c h.rq').2.1 i
  | boot a => obtain ⟨g, _, _, _, l, rfl⟩ := boot_inv a; exact ((fr_put.trans fr_close).st h.rq').2.1 i
  | @mine c b t s m u o =>
    obtain ⟨x, y, z, -⟩ := mine_eq (E := E) (w := w) (c := c) (b := b); refine ⟨x ▸ i.old (by simp [Ap, x]) (by simp [World.pay, y]), by simpa only [Full, Ap, x] using i.un, y ▸ i.ac, fun d n => ?_, i.wf⟩
    rcases mem_append.1 (z ▸ n) with n | n; exact i.ch d n; rw [mem_singleton.1 n]; exact ⟨⟨t, s, u, o⟩, i.ch c m⟩
end LedgerRules.HushGames
