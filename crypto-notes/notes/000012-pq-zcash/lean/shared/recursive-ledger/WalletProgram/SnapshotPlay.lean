import WalletProgram.PlugPlay
/-! Plug.play, where emit also learns that the host ends its step as a snapshot of the last world Z. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w v : World P}
theorem Play.fin (p : Play U E w) : w = {} ∨ Fin U E w := by
  cases p with
  | nil => exact .inl rfl
  | cons p t h => have pv := p.cons t h; obtain ⟨u, x, rfl⟩ := Option.map_eq_some_iff.1 t; exact .inr ⟨pv, ⟨h.gen, h.rq, h.act, h.st⟩, by rw [ring_def]; exact all_eq_true.1 (Option.filter_eq_some_iff.1 x).2⟩
namespace PlugPrims
variable {A : Prop}
/-- if A, the act is said for the first time -/
def Once (A : Prop) (w : World P) (x : In N P.Msg P.Req P.Rep) : Prop := A → ∀ j a g hd, x = .act j a g hd → ∀ r ∈ w.recs, r.use = true → r.id ≠ j
attribute [local irreducible] close feed emit answer mine
variable (U E A) in
inductive Prim : World P → World P → Prop
  | soft {w : World P} {v : World P} : Soft U E w v → (.live ∈ v.alarm → .live ∈ w.alarm) → Prim w v
  | feed {w : World P} {i co x h} : w.hosts[i]? = some h → Pre E w h x → U.word co → Once A w x → Prim w (feed E i co w x)
  | boot {w : World P} {v : World P} {i own grp born upto src adv ro on co} : move E w (.boot i own grp born upto src adv ro on co) = some v → Prim w v
  | answer {w : World P} {k co no} : U.word co → Prim w (answer E w k co no)
  | mine {w : World P} {c b t s} : c ∈ w.chains → U.blk c b t → N.ok c b t = some s → sigOk E w s = true → (∀ e ∈ w.chains, under (e.drop N.fin) c = true) →
      (weight w.best < weight (b :: c) ∨ under ((b :: c).drop N.fin) w.best = true) → Prim w (mine E w c b)
theorem Prim.to (p : Prim U E A w v) : HushGames.Prim U E w v := by
  cases p with | soft a => exact .soft a | feed a b c => exact .feed a b c | boot a => exact .boot a | answer a => exact .answer a | mine a b c d e f => exact .mine a b c d e f
variable (U E A) in
inductive Prims : World P → World P → Prop
  | refl : ∀ {w}, Prims w w | snoc : ∀ {w v u}, Prims w v → Prim U E A v u → Prims w u
theorem Prims.trans {u} (a : Prims U E A w v) (b : Prims U E A v u) : Prims U E A w u := by induction b with | refl => exact a | snoc _ p i => exact i.snoc p
theorem Prims.le (a : Prims U E A w v) : Le w v := by induction a with | refl => exact .refl _ | snoc _ p i => exact i.trans p.to.le
variable (U E A) in
def Go (w v : World P) : Prop := Prims U E A w v ∧ (v.hosts.map (fun h => (h.own, h.grp)) = w.hosts.map fun h => (h.own, h.grp)) ∧ (Who E w → Who E v)
theorem Go.refl : Go U E A w w := ⟨.refl, rfl, id⟩
theorem Go.trans {u} (a : Go U E A w v) (b : Go U E A v u) : Go U E A w u := ⟨a.1.trans b.1, b.2.1.trans a.2.1, b.2.2 ∘ a.2.2⟩
theorem FormOwner.who {i} (f : Fm E i w v) (a : Who E w) : Who E v := fun r m => by
  obtain ⟨l, e, p⟩ := f.recs; rw [f.same.2.2.2]
  have z : (∃ h ∈ w.hosts[r.h]?, r.who = h.who E r.m) → ∃ h ∈ v.hosts[r.h]?, r.who = h.who E r.m := fun ⟨h, x, y⟩ => let ⟨g, s, t⟩ := who_og (E := E) f.og.symm x; ⟨g, s, t ▸ y⟩
  rcases mem_append.1 (e ▸ m) with m | m; exact (a r m).imp_right fun b x y => z (b x y); exact ⟨(p r m).1.2, fun _ _ => z ((p r m).1.1 ▸ (p r m).2)⟩
theorem Go.feed {u i co x} (a : Go U E A u w) (h : ∀ g ∈ w.hosts[i]?, Pre E w g x := by exact fun _ _ => trivial) (c : U.word co := by assumption) (o : Once A w x := by exact fun _ => nofun) : Go U E A u (feed E i co w x) := by
  cases e : w.hosts[i]?; (have : LedgerRules.HushGames.feed E i co w x = w := by unfold LedgerRules.HushGames.feed; rw [e]); rwa [this]
  exact a.trans ⟨.snoc .refl (.feed e (h _ e) c o), (feed_fm ..).og, (feed_fm ..).who⟩
theorem who_e (o : v.hosts.map (·.e) = w.hosts.map (·.e)) (n : w.acts.length ≤ v.acts.length) (r : ∀ x ∈ v.recs, x.lie = true ∧ x.use = false ∨ ∃ y ∈ w.recs, y.le x ∧ (x.back = false → y.back = false)) (a : Who E w) : Who E v := fun x m => by
  rcases r x m with z | ⟨y, u, z, b⟩; exact ⟨fun t => (nomatch z.2.symm.trans t), fun t => nomatch z.1.symm.trans t⟩
  rw [show x.h = y.h from congrArg (·.h) z.1, show x.m = y.m from congrArg (·.m) z.1, show x.id = y.id from congrArg (·.id) z.1, show x.who = y.who from congrArg (·.who) z.1, show x.lie = y.lie from congrArg (·.lie) z.1, show x.use = y.use from congrArg (·.use) z.1]
  refine (a y u).imp (fun p q => Nat.lt_of_lt_of_le (p q) n) fun p s t => ?_; obtain ⟨h, j, k⟩ := p s (b t); obtain ⟨g, s, t⟩ := who_og (E := E) (og_e o).symm j; exact ⟨g, s, t ▸ k⟩
theorem Go.answer {u k co no} (a : Go U E A u w) (c : U.word co) : Go U E A u (answer E w k co no) := by
  obtain ⟨x, o, -, b⟩ := answer_eq (E := E) (w := w) (k := k) (co := co) (no := no)
  refine a.trans ⟨.snoc .refl (.answer c), og_e o, who_e o (by simp [x]) fun r m => .inr ?_⟩
  rcases b with ⟨b, -⟩ | ⟨s, _, _, _, _, y, z, b⟩ <;> rw [b] at m; exact ⟨r, m, .refl r, id⟩
  rcases mem_or_eq_of_mem_set m with m | rfl; exact ⟨r, m, .refl r, id⟩; exact ⟨s, mem_of_getElem? y, ⟨rfl, (absurd z ·)⟩, id⟩
theorem hosts_e (o : v.hosts.map (·.e) = w.hosts.map (·.e)) : ∀ h ∈ v.hosts, ∃ g ∈ w.hosts ++ w.snaps, g.e = h.e := fun h m => let ⟨g, a, b⟩ := mem_map.1 (o ▸ mem_map_of_mem m); ⟨g, mem_append_left _ a, b⟩
theorem Go.soft {u} (a : Go U E A u w) (v) (st : St U E w v := by exact Fr.st .of) (o : v.hosts.map (·.e) = w.hosts.map (·.e) := by rfl) (r : v.recs.map (·.e) = w.recs.map (·.e) := by rfl)
    (b : ∀ x ∈ v.recs, x.back = false → x ∈ w.recs := by exact fun _ m _ => m) (n : w.now ≤ v.now := by exact Nat.le_refl _) (c : w.acts <+: v.acts := by exact prefix_rfl) (t : v.vault ⊆ w.vault := by exact fun _ => id)
    (l : ∀ g ∈ v.alarm, g ∈ w.alarm ∨ g = .live := by exact fun _ => .inl) (s : v.chains = w.chains ∧ v.best = w.best ∧ v.snaps = w.snaps ∧ v.files = w.files ∧ v.dead = w.dead := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (lv : .live ∈ v.alarm → .live ∈ w.alarm := by exact id) : Go U E A u v :=
  a.trans ⟨.snoc .refl (.soft ⟨⟨n, s.1 ▸ prefix_rfl, s.2.2.1 ▸ fun _ => id, c, recs_e r⟩, st, s, hosts_e o, t, ⟨[], by simp [r], nofun⟩, l, .inl ∘ lv⟩ lv), og_e o, who_e o c.length_le fun x m => .inr <| by
    cases e : x.back; exact ⟨x, b x m e, .refl x, fun _ => e⟩; obtain ⟨y, p, q⟩ := mem_map.1 (r ▸ mem_map_of_mem m); exact ⟨y, p, ⟨by rw [← q]; rfl, fun _ => q.symm⟩, nofun⟩⟩
theorem arms_e {h : Host P} {f} (a : ∀ x, (f x).e = x.e) : (h.arms f).e = h.e := by simp only [Host.e, Host.arms, map_map, Function.comp_def, a]
theorem reset_e {h : Host P} : h.reset.e = h.e := arms_e (h := h) (f := ({ · with owe := none })) fun _ => rfl
theorem Go.at {u i f} (a : Go U E A u w) (h : ∀ x, (f x).e = x.e) : Go U E A u (w.at i f) := a.soft _ (o := map_modify' h ..)
theorem go_fold {α} {f : World P → α → World P} {u} : ∀ {l : List α} {w}, (∀ v, ∀ a ∈ l, Go U E A u v → Go U E A u (f v a)) → Go U E A u w → Go U E A u (l.foldl f w)
  | [], _, _, a => a | x :: l, w, h, a => go_fold (l := l) (w := f w x) (fun v b m => h v b (mem_cons_of_mem _ m)) (h _ x mem_cons_self a)
theorem go_pass {i h slow co} (c : U.word co) (a : Who E w) : Go U E A w (pass E w i h slow co) := by
  unfold pass; extract_lets w1 nw net w2 w3 w5 w4
  have n (v y) (g : Go U E A w v) : Go U E A w (net v y) := by unfold net; split; exact g.feed fun _ _ => ‹_›; exact g
  have g1 : Go U E A w w1 := by unfold w1; split; exact .refl; exact Go.refl.at fun x => arms_e (h := x) (f := fun a => { a with t0 := w.best.length, owe := a.owe.filter fun _ => w.now ≤ x.beat + N.gap }) fun _ => rfl
  have g2 : Go U E A w w2 := go_fold (fun v y _ => n v y) (n _ _ (g1.at fun _ => rfl))
  have g3 : Go U E A w2 w3 := go_fold (fun v (r, k) m g => by
    dsimp only; split; exact g; split; exact g.at fun _ => arms_e fun _ => by split <;> rfl
    rename_i z _; simp only [Bool.or_eq_true, not_or, bne_iff_ne, Decidable.not_not, Bool.not_eq_true] at z; have m := mem_zipIdx_iff_getElem?.1 m
    have e : ((answer E v k co false).recs.modify k ({ · with back := true })).map (·.e) = (answer E v k co false).recs.map (·.e) := map_modify' (by exact fun _ => rfl) ..
    have g' := g.answer (k := k) (no := false) c
    refine (g'.soft _ (Fr.st (.of (d := map_modify' (by exact fun _ => rfl) ..))) (r := e) (b := fun x u y => ?_)).feed fun t u => .inl ?_
    · obtain ⟨j, u⟩ := mem_iff_getElem?.1 u; simp only [getElem?_modify] at u; obtain ⟨s, u', rfl⟩ := Option.map_eq_some_iff.1 u; split at y; cases y; rw [if_neg ‹_›]; exact mem_of_getElem? u'
    obtain ⟨s, s1, s2⟩ := g'.1.le.recs k r m; obtain ⟨t0, t1, t2⟩ := (g2.2.2 a r (mem_of_getElem? m)).2 z.1.1.1.2 z.1.1.2; obtain ⟨t', t3, t4⟩ := who_og (E := E) g'.2.1 u
    cases (z.1.1.1.1 ▸ t1 : _ = _).symm.trans t3; have sw : s.who = r.who := congrArg (·.who) s2.1
    have : s.ans ≠ none := by
      rcases (answer_eq (E := E) (w := v) (k := k) (co := co) (no := false)).2.2.2 with ⟨b, d⟩ | ⟨_, _, _, _, _, y, _, b⟩ <;> rw [b] at s1; exact d s s1 (by rw [sw]; intro x; simp [x] at z)
      rw [getElem?_set_self (List.getElem?_eq_some_iff.1 y).1] at s1; cases s1; nofun
    exact ⟨{ s with back := true }, mem_iff_getElem?.2 ⟨k, by simp [s1]⟩, congrArg (·.q) s2.1, by cases y : s.ans <;> simp_all, sw.trans (t4 ▸ t2)⟩) .refl
  have g4 : Go U E A w w4 := by unfold w4; split; exact (g2.trans g3).feed; exact ((g2.trans g3).feed (co := co)).feed
  exact ((g4.feed (co := co)).feed (co := co)).at fun _ => by split <;> rfl
theorem prims_move {m} (hs : U.word m.co ∧ ∀ p b t, m = .mine p b t → ∀ c ∈ w.chain p, U.blk c b t) (ag : A → ∀ i j s c, m ≠ .act i (.inr j) s c) (a : Who E w) (h : move E w m = some v) : Prims U E A w v ∧ Who E v := by
  have go (g : Go U E A w v) : Prims U E A w v ∧ Who E v := ⟨g.1, g.2.2 a⟩; have h0 := h; have hc := hs.1
  cases m <;> simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some, grd, Bool.and_eq_true] at h
  case boot => refine ⟨.snoc .refl (.boot h0), ?_⟩; obtain ⟨g, _, _, _, l, rfl⟩ := boot_inv h0; exact (close_fm (h := g) (put_at (E := E) (h := g) l).1 rfl).who ((put_at l).2.2 a)
  case image =>
    obtain ⟨s, x, rfl⟩ := h; obtain ⟨x, l⟩ := Option.filter_eq_some_iff.1 x; have p := put_at (E := E) (h := { s.reset with gets := [], on := [] }) (of_decide_eq_true l)
    exact ⟨.snoc .refl (.soft ⟨put_le, fr_put.st, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun g m => (p.2.1 g m).elim (fun e => ⟨s, mem_append_right _ (mem_of_getElem? x), e ▸ reset_e.symm⟩) fun m => ⟨g, mem_append_left _ m, rfl⟩,
      fun _ => id, ⟨[], by simp [put_e], nofun⟩, fun _ => .inl, .inl⟩ id), p.2.2 a⟩
  case mine =>
    obtain ⟨c, x, s, y, _, g, rfl⟩ := h; have e := mine_e (E := E) (w := w) (c := c) (b := ‹_›)
    exact ⟨.snoc .refl (.mine (mem_of_find?_eq_some x) (hs.2 _ _ _ rfl c x) y g.1.1.1.1 (all_eq_true.1 g.1.2) (by simpa using g.2)), who_e e.2 (by simp [e.1]) (fun r m => .inr ⟨r, e.1.2.2.2.2.2.2.2.2 ▸ m, .refl r, id⟩) a⟩
  case lie =>
    subst h; refine ⟨.snoc .refl (.soft ⟨⟨Nat.le_refl _, prefix_rfl, fun _ => id, prefix_rfl, recs_app⟩, (fr0.add rfl).st, ⟨rfl, rfl, rfl, rfl, rfl⟩, hosts_e rfl, fun _ => id, ⟨_, map_append, by simp [Rec.e]⟩, fun _ => .inl, .inl⟩ id),
      who_e (w := w) rfl (Nat.le_refl _) (fun r m => (mem_append.1 m).symm.imp (fun m => by cases mem_singleton.1 m; exact ⟨rfl, rfl⟩) fun m => ⟨r, m, .refl r, id⟩) a⟩
  case act i b sure _ =>
    obtain ⟨g, u, x, e, _, y, _, z, rfl⟩ := h; apply go
    have p (t : World P) (t1 : t.acts = w.acts ++ b.getLeft?.toList) (t2 : t.recs = w.recs) (t3 : t.chains = w.chains) (t4 : t.hosts = w.hosts) {q r} : ∀ g ∈ t.hosts[i]?, Pre E t g (.act (b.getRight?.getD w.acts.length) x q r) := by
      intro g' u'; rw [t4] at u'; cases u.symm.trans u'; refine ⟨by rw [t1]; cases b; (cases e; exact getElem?_concat_length); exact (congrArg (·[_]?) (append_nil _)).trans e, ?_, y.1.1, fun m n => ?_⟩
      · have := y.2; unfold Host.accs shared Grp.key World.joined at this ⊢; rwa [t2]
      · simp only [World.asked, World.chain, t2, t3] at n z ⊢; cases b
        · simp only [any_eq_false, Bool.and_eq_true, beq_iff_eq]; exact fun r s f => by have := (a r s).1 f.1.1; simp at f; omega
        · simp only [Sum.isLeft, Bool.false_or, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, all_eq_true, Bool.not_eq_true'] at z; obtain ⟨s, -, ⟨⟨-, j⟩, -⟩, k⟩ := z; exact (k m (j ▸ n)).1
    have g1 := (Go.refl (U := U) (E := E) (A := A)).soft { w with acts := w.acts ++ b.getLeft?.toList } (st_new fun t m => by cases b <;> simp at m; cases e; exact m ▸ y.1.2) (c := prefix_append ..)
    have o : A → ∀ r ∈ w.recs, r.use = true → r.id ≠ b.getRight?.getD w.acts.length := fun t r s u => by cases b; exact Nat.ne_of_lt ((a r s).1 u); exact absurd rfl (ag t _ _ _ _)
    by_cases y : b.isRight = true ∧ sure = true
    · rw [if_pos y]; exact Go.refl.feed (p _ (by cases b; exact nomatch y.1; exact (append_nil _).symm) rfl rfl rfl) hc fun t _ _ _ _ e => by cases e; exact o t
    · rw [if_neg y]; refine (g1.soft (tell E _ _ x)).feed ?_ hc (fun t _ _ _ _ e => by cases e; exact o t); apply p <;> rfl
  case new => obtain ⟨g, rfl⟩ := h; exact go (Go.refl.soft _ (st_new fun _ m => mem_singleton.1 m ▸ g) (c := prefix_append ..))
  case press => subst h; exact go (Go.refl.answer hs.1)
  case reply => obtain ⟨_, u, r, x, _, y, _, z, rfl⟩ := h; exact go (Go.refl.feed fun _ u' => by cases u.symm.trans u'; exact .inl ⟨r, mem_of_getElem? x, rfl, y, by simpa using z.1.1⟩)
  case forge => obtain ⟨_, u, _, z, rfl⟩ := h; exact go (Go.refl.feed fun _ u' => by cases u.symm.trans u'; exact .inr ⟨z.1.1, by simpa using z.1.2, z.2⟩)
  case pass => obtain ⟨_, _, rfl⟩ := h; exact go (go_pass hs.1 a)
  case drop => obtain ⟨_, _, rfl⟩ := h; exact go (Go.refl.soft _ (o := by rw [map_map]; exact map_congr_left fun _ _ => arms_e fun _ => by split <;> rfl)).feed
  case mean => obtain ⟨_, _, rfl⟩ := h; exact go (Go.refl.soft _)
  case net => obtain ⟨z, rfl⟩ := h; exact go (Go.refl.feed fun _ _ => z)
  case lose => obtain ⟨_, rfl⟩ := h; exact go (Go.refl.soft _ (o := by rw [map_map]; exact map_congr_left fun _ _ => by simp only [Function.comp]; split; exact reset_e (h := ‹_›); rfl) (t := filter_sublist.subset))
  case wait => subst h; exact go (Go.refl.soft _ (n := Nat.le_add_right ..))
  all_goals subst h; exact go Go.refl.feed
variable (U E A) in
/-- plays in which liveOk has held after each move -/
inductive Play : World P → Prop
  | nil : Play {} | cons {w : World P} {m : Move P} {v : World P} : Play w → (A → ∀ i j s c, m ≠ .act i (.inr j) s c) → step E w m = some v → U.Has w m v → v.hosts.all (liveOk E v) = true → Play v
theorem Play.to (p : Play U E A w) : HushGames.Play U E w := by induction p with | nil => exact .nil | cons _ _ t h _ i => exact i.cons t h
theorem Play.ind {I : World P → Prop} (f : E.wf = true) (z : I {}) (s : ∀ w v, I w → WInv U E w → Prim U E A w v → I v) (p : Play U E A w) : I w := by
  suffices Who E w ∧ I w from this.2
  induction p with
  | nil => exact ⟨nofun, z⟩
  | @cons w m v p ag t h o i =>
    obtain ⟨u, x, rfl⟩ := Option.map_eq_some_iff.1 t; obtain ⟨a, b⟩ := prims_move ⟨h.co, h.blk⟩ ag i.1 (Option.filter_eq_some_iff.1 x).1
    have e : u.ring .live (u.hosts.all (liveOk E u)) = u := by rw [ring_def] at o; rw [show u.hosts.all (liveOk E u) = true from o]; rfl
    rw [e] at h ⊢; refine ⟨b, ?_⟩; have n : U.Inp u := ⟨h.gen, h.rq, h.act, h.st⟩
    suffices ∀ v, Prims U E A w v → Le v u → I v ∧ WInv U E v from (this u a (.refl u)).1
    intro v a; induction a with
    | refl => exact fun _ => ⟨i.2, p.to.winv f⟩
    | snoc _ q j => exact fun e => have j := j (q.to.le.trans e); ⟨s _ _ j.1 j.2 q, q.to.winv (n.le e) j.2⟩
end PlugPrims
end LedgerRules.HushGames
namespace LedgerRules.ConsentProgram.PlugPlay
section
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI LawL sigOk weight Book Eqv Prim Pre Play emit)
variable {N : Net} {E : Env} {L : Link N E} (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N)
structure Plug where
  (Z : World L.prog) (A : Prop)
  (Gl : World L.prog → Prop) (F : World L.prog → L.File → Prop) (R : World L.prog → HE L.prog → List E.I → Prop)
  K : World L.prog → HE L.prog → List E.I → List (GOut L) → Prop      -- outputs still to be read
  nil : Gl {}
  (fle : ∀ {w v f}, Le w v → F w f → F v f) (rle : ∀ {w v e V}, Le w v → WInv U G w → WInv U G v → R w e V → R v e V)
  eqv : ∀ {w v}, Eqv w v → (Gl w → Gl v) ∧ ∀ {e V l}, K w e V l → K v e V l
  soft : ∀ {w v}, (.live ∈ World.alarm v → .live ∈ World.alarm w) → HushGames.Soft U G w v → WInv U G w → WInv U G v → Gl w → Gl v
  answer : ∀ {w k co no z}, U.word co → WInv U G w → Le (HushGames.answer G w k co no) z → HushGames.Fin U G z → Gl w → Gl (HushGames.answer G w k co no)
  mine : ∀ {w c b z}, Prim U G w (HushGames.mine G w c b) → (∃ t s, U.blk c b t ∧ N.ok c b t = some s ∧ sigOk G w s = true) → c ∈ w.chains → U.ch (b :: c) → (∀ e ∈ w.chains, e.drop N.fin <:+ c) → WInv U G w → CI w → Le (HushGames.mine G w c b) z → HushGames.Fin U G z → Gl w → Gl (HushGames.mine G w c b)
  disk : ∀ {w e V}, J S U G w e V → R w e V → ∀ f ∈ (L.prog.disk e.st).1, F w f
  /-- a new life: the notes of the line come from a snapshot with the same disk, or are empty -/
  boot : ∀ {w e}, WInv U G w → J S U G w e [] → Gl w → e.st.2.s.core = none → e.st.2.s.misc.1 = 0 → e.st.2.s.cards = [] → e.armed = [] → e.shown = none → (∀ f ∈ e.st.2.fs, F w f) → (∀ y ∈ e.st.2.out, Fact U G w e none e.st.2 y) →
    (e.know = [] ∧ e.stop = [] ∧ e.sig = [] ∧ (e.mix = false → e.st.2.fs = []) ∨ ∃ s V, J S U G w s V ∧ R w s V ∧ e.st.2.fs = (L.prog.disk s.st).1 ∧ (e.own, e.grp, e.born, e.know, e.stop, e.sig, e.nay, e.mix) = (s.own, s.grp, s.born, s.know, s.stop, s.sig, s.nay, s.mix)) →
    ∀ a b, K w { e with got := a, gots := b } [] e.st.2.out
  /-- by pstep -/
  step : ∀ {w h b x co V z}, HushGames.PlugPrims.Once A w x → Le w z → HushGames.Fin U G z → (∃ s ∈ z.snaps, s.own = h.own ∧ s.grp = h.grp ∧ s.born = h.born) → Gl w → J S U G w h.e V → R w h.e V → Pre G w h x → Book G w h x b → let h0 := { h.st.2 with out := [] }
    Cx U G w b.e h0 x co → M S U G w b.e h0 V → let t := h0.step (1000 * w.now) co x
    ∃ V, M S U G w b.e t V ∧ (∀ y ∈ t.out, Fact U G w b.e (some x) t y) ∧ ∀ a c, K w { b.e with st := ⟨_, t⟩, got := a, gots := c } V t.out
  emit : ∀ {z w i co h V x y l}, (∀ t ∈ ((y :: l).foldl (emit G i co) w).hosts[i]?, t ∈ Z.snaps) → Hot S U G z w i h V → Le (emit G i co w y) z → Fact U G w h.e x h.st.2 y → (∀ j a ag hd, x = some (.act j a ag hd) → w.acts[j]? = some a) → Gl w → K w h.e V (y :: l) →
    Gl (emit G i co w y) ∧ ∀ t ∈ (emit G i co w y).hosts[i]?, K (emit G i co w y) t.e V l
  done : ∀ {w e V}, K w e V [] → R w e V
end
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI LawL sigOk weight Book Eqv Prim Pre Play emit close)
variable {N : Net} {E : Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} (Λ : Laws L S U G) (p : Plug S U G) {w v z : World L.prog} {e e' : HE L.prog} {V : List E.I} {g : Cfg N}
attribute [local irreducible] HushGames.close HushGames.feed HushGames.emit HushGames.answer HushGames.mine
theorem SnapshotMap.to {h : Host L g} (m : M S U G w e h V) (a : e'.own = e.own ∧ e'.grp = e.grp) (b : e.heard ⊆ e'.heard) (c : e.last ≤ e'.last) (d : ∀ o ∈ e.ok, ∃ o' ∈ e'.ok, o ≤ o')
    (f : ∀ s ∈ e'.shown, ∃ k ∈ h.s.sig.kv, k.2.2.1 ≠ 0 ∧ Gots w e'.gots h.s.sig k.2.2.2 ∧ At w s.1 (·.length ≤ h.s.sig.mx)) : M S U G w e' h V :=
  have x : XO S U G w e' g = XO S U G w e g := by unfold XO HE.who HE.g; rw [a.1, a.2]
  ⟨x ▸ m.inv, m.nil, m.fs, fun k u => (m.key k u).imp_right (.imp_right fun y n => (y n).imp_right fun ⟨c, q, r, s, t, v⟩ => ⟨c, q, r, s, t, b v⟩), m.hs.trans b, Nat.le_trans m.seen (Nat.mul_le_mul_left _ c),
    fun n => let ⟨o, q, r⟩ := m.ok n; let ⟨o', s, t⟩ := d o q; ⟨o', s, Nat.le_trans r t⟩, m.top, m.found, f, m.cd, m.via⟩
theorem tip_kv {s : L.prog.St} {k} (u : k ∈ s.2.s.sig.kv) : L.prog.tip s = L.up k.2.1.tip := by
  obtain ⟨c, a, rfl⟩ := Option.map_eq_some_iff.1 u; show L.up _ = _; rw [a]; rfl
theorem mx_ge {s : Sig E} {k} (u : k ∈ s.kv) : k.2.1.ids.size ≤ s.mx := by simp only [Sig.mx, Option.mem_def.1 u]; exact Nat.le_max_right ..
def Vlt (G : HushGames.Env N) (w : World L.prog) : Prop := ∀ y ∈ w.vault, ∀ x ∈ G.grps[y.1.2]?, x.key w = some (N.many y.2)
structure Rest (w : World L.prog) (i : Option Nat) : Prop where
  (ci : CI w) (files : ∀ f ∈ w.files, FOk S U G w f ∧ p.F w f) (vlt : Vlt G w) (gl : p.Gl w) (ok : ∀ h ∈ w.hosts ++ w.snaps, ∀ o ∈ h.ok, o ≤ w.now)
  hosts : ∀ h, (h ∈ w.snaps ∨ ∃ j, some j ≠ i ∧ w.hosts[j]? = some h) → ∃ V, J S U G w h.e V ∧ p.R w h.e V
variable {p}
include Λ
theorem StepOrder.le (x : Le w v) (i : WInv U G w) (j : WInv U G v) (a : J S U G w e V) : J S U G v e V := ⟨a.own.le x, a.u, a.m.le Λ x i j⟩
theorem Fact.le {h : Host L g} {x y} (l : Le w v) (n : v.now = w.now) (i : WInv U G w) (j : WInv U G v) (a : e'.grp = e.grp) (b : e'.shown = e.shown ∨ ∃ k, Lit w h.s k) (f : Fact U G w e x h y) : Fact U G v e' x h y := by
  have lt {k} (u : Lit w h.s k) : Lit v h.s k := by unfold Lit; rw [n]; exact u
  cases f with
  | dull d => exact .dull d | shw p q r s t => exact .shw p (lt q) r s t | press p q r s => exact .press (lt p) q r s | job p q r => exact .job (lt p) q r | «show» p q r => exact .show (lt p) q r
  | send p q r s t => exact .send (lt p) q r (s.le l) t
  | key p q r s t => exact .key p q (b.elim (·.trans r) fun ⟨k, u⟩ => absurd (s k u.1) u.2.2.2.1) s t
  | keep d => obtain ⟨y, p, q⟩ := d; exact .keep ⟨y, by unfold HE.g at p ⊢; rwa [a], HushGames.key_mono Λ.A i j l.ap (e.mem p) q⟩
theorem disk_ok (a : J S U G w e V) : ∀ f ∈ (L.prog.disk e.st).1, FOk S U G w f := fun f u => by
  have m := a.m; generalize e.st = s at m u; obtain ⟨g, h⟩ := s; simp only [Link.prog, State.disk] at u m; cases c : h.s.core <;> rw [c] at u; exact m.fs f u
  cases mem_singleton.1 u; have k := m.key _ (kv_mem c); have r := m.inv.core _ c; rw [TU_cfg Λ] at r
  exact ⟨⟨g, k.1⟩, ⟨_, V, r, rfl, rfl⟩, k.2.1, ⟨m.inv.sig.fn, m.inv.sig.fs⟩, fun q t => (m.inv.pend q t).2 _ (kv_mem c)⟩
theorem Rest.to {i i'} (r : Rest p w i) (x : Le w v) (a : WInv U G w) (b : WInv U G v) (ci : CI v) (f : v.files = w.files) (t : ∀ y ∈ v.vault, y ∈ w.vault ∨ ∀ x ∈ G.grps[y.1.2]?, x.key w = some (N.many y.2)) (gl : p.Gl v)
    (ok : ∀ h ∈ v.hosts ++ v.snaps, (∃ g ∈ w.hosts ++ w.snaps, g.ok = h.ok) ∨ ∀ o ∈ h.ok, o ≤ v.now) (hs : ∀ h, (h ∈ v.snaps ∨ ∃ j, some j ≠ i' ∧ v.hosts[j]? = some h) → ∃ g, g.e = h.e ∧ (g ∈ w.snaps ∨ ∃ j, some j ≠ i ∧ w.hosts[j]? = some g)) : Rest p v i' :=
  ⟨ci, fun y u => (r.files y (f ▸ u)).imp (·.le x) (p.fle x), fun y u k s => HushGames.key_mono Λ.A a b x.ap (mem_of_getElem? s) ((t y u).elim (r.vlt y · k s) (· k s)), gl,
    fun h u => (ok h u).elim (fun ⟨g, s, q⟩ o m => Nat.le_trans (r.ok g s o (q ▸ m)) x.now) id, fun h u => let ⟨g, q, s⟩ := hs h u; let ⟨V, c, d⟩ := r.hosts g s; ⟨V, q ▸ c.le Λ x a b, q ▸ p.rle x a b d⟩⟩
theorem Rest.soft (r : Rest p w none) (x : Le w v) (a : WInv U G w) (b : WInv U G v) (ci : CI v) (f : v.files = w.files) (t : v.vault ⊆ w.vault) (gl : p.Gl v) (s : v.snaps = w.snaps)
    (hs : ∀ h ∈ v.hosts, ∃ g ∈ w.hosts ++ w.snaps, g.e = h.e) : Rest p v none :=
  have z (h) (u : h ∈ v.hosts ++ v.snaps) : ∃ g ∈ w.hosts ++ w.snaps, g.e = h.e := (mem_append.1 u).elim (hs h) fun u => ⟨h, mem_append_right _ (s ▸ u), rfl⟩
  r.to Λ x a b ci f (fun _ u => .inl (t u)) gl (fun h u => let ⟨g, c, d⟩ := z h u; .inl ⟨g, c, congrArg HE.ok d⟩) fun h u =>
    let ⟨g, c, d⟩ := z h (mem_append.2 (u.symm.imp_left fun ⟨_, _, u⟩ => mem_of_getElem? u)); ⟨g, d, (mem_append.1 c).symm.imp_right fun c => let ⟨j, u⟩ := mem_iff_getElem?.1 c; ⟨j, nofun, u⟩⟩
theorem emits_hot {i co x} : ∀ (os : List _) {w : World L.prog} {h}, Rest p w (some i) → Hot S U G z w i h V → Le (os.foldl (emit G i co) w) z → (∀ t ∈ (os.foldl (emit G i co) w).hosts[i]?, t ∈ p.Z.snaps) → (∀ y ∈ os, Fact U G w h.e x h.st.2 y) →
    (∀ j a ag hd, x = some (.act j a ag hd) → w.acts[j]? = some a) → p.K w h.e V os → let u := os.foldl (emit G i co) w; Rest p u (some i) ∧ ∃ t, Hot S U G z u i t V ∧ p.R u t.e V ∧ t.st = h.st
  | [], _, h, r, a, _, _, _, _, k => ⟨r, h, a, p.done k, rfl⟩
  | o :: os, w, h, r, a, l, zq, f, ac, k => by
    have fm := HushGames.emit_fm (E := G) i co w o; have l1 := (HushGames.emits_fm i co os _).le.trans l; obtain ⟨ef, vt⟩ := HushGames.emit_ef (E := G) (co := co) a.at' o; obtain ⟨⟨t, t1, t2, -, t3⟩, ot⟩ := ef.get a.at'
    have wi := ((HushGames.fr_emit o).st (a.fin.ins.le l1).rq').2.1 a.wi; have fo := f o mem_cons_self; obtain ⟨gl, k'⟩ := p.emit zq a l1 fo ac r.gl k; have ci := a.ci.of fm.same.2.1 fm.same.2.2.1
    rw [foldl_cons] at l zq ⊢; generalize emit G i co w o = v at *; have j := a.j.le Λ fm.le a.wi wi
    have sh : t.shown = h.shown ∨ ∃ k, Lit w h.st.2.s k ∧ ∀ s ∈ t.shown, s.1 = L.up k.2.1.tip := by cases fo <;> first | exact .inl t3 | (rename_i d; cases o <;> first | exact .inl t3 | cases d) | exact .inr ⟨_, ‹_›, by rw [t3]; rintro _ ⟨⟩; rfl⟩
    have gt (k u n) := (a.got k u n).imp_left fun q y m => At.le fm.le (q y m)
    obtain ⟨own, grp, born, upto, st, ln, armed, last, got, ok, began, heard, gots, _, shown, _⟩ := t; simp only [HE.fix, HushGames.Host.e, HE.mk.injEq, true_and] at t2
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := t2
    refine (emits_hot os (r.to Λ fm.le a.wi wi ci ef.same.2 (fun y u => (vt y u).imp_right fun qs x m => ?_) gl (fun y u => .inl ?_) fun y u => ⟨y, rfl, u.imp (ef.same.1 ▸ ·) fun ⟨j, n, u⟩ => ⟨j, n, ot j (fun q => n (q ▸ rfl)) ▸ u⟩⟩)
      ⟨a.fin, wi, ci, t1, ⟨⟨j.own.cfg, j.own.own, j.own.heard, j.own.last⟩, j.u, j.m.to ⟨rfl, rfl⟩ (fun _ => id) (Nat.le_refl _) (fun o u => ⟨o, u, Nat.le_refl _⟩) fun s u => ?_⟩, l1, a.snap, gt⟩ l zq
      (fun y u => (f y (mem_cons_of_mem _ u)).le Λ fm.le fm.same.1 a.wi wi (by exact rfl) (by exact sh.imp_right fun ⟨k, q, _⟩ => ⟨k, q⟩)) (fm.same.2.2.2 ▸ ac) (k' _ t1) :)
    · obtain ⟨q, s⟩ := qs; subst q; cases fo; contradiction; rename_i d; obtain ⟨_, d, q⟩ := d; obtain ⟨j, d1, d2⟩ := Option.bind_eq_some_iff.1 d; rw [s, show h.grp = _ from d1] at m; cases d2.symm.trans m; exact q
    · rcases mem_append.1 u with u | u; rotate_left; exact ⟨y, mem_append_right _ (ef.same.1 ▸ u), rfl⟩
      obtain ⟨n, u⟩ := mem_iff_getElem?.1 u; by_cases q : n = i
      · subst q; cases t1.symm.trans u; exact ⟨h, mem_append_left _ (mem_of_getElem? a.at'), rfl⟩
      · exact ⟨y, mem_append_left _ (mem_of_getElem? (ot n q ▸ u)), rfl⟩
    · rcases sh with sh | ⟨k, q, sh⟩; exact j.m.shown s (sh ▸ u : s ∈ h.shown)
      obtain ⟨c, c1, c2, -⟩ := (j.m.key k q.1).2.1; exact ⟨k, q.1, q.2.2.2.1, (gt k q.1 q.2.2.2.1).1, c, c1, c2.trans (sh s u).symm, Nat.le_trans (Nat.le_of_eq (j.m.view Λ wi q.1 c1 c2).2.1.symm) (mx_ge q.1)⟩
theorem close_rest {i co old tok x} {h : HushGames.Host L.prog} (r : Rest p w (some i)) (wi : WInv U G w) (lt : i < w.hosts.length) (l : Le (close G w i co h old tok h.st.2.out) p.Z) (fin : HushGames.Fin U G p.Z)
    (o : Own G w h.e h.st.1) (m : M S U G w h.e h.st.2 V) (ok : ∀ o ∈ h.ok, o ≤ w.now) (f : ∀ y ∈ h.st.2.out, Fact U G w h.e x h.st.2 y) (ac : ∀ j a ag hd, x = some (.act j a ag hd) → w.acts[j]? = some a)
    (k : ∀ a c, p.K w { h.e with got := a, gots := c } V h.st.2.out) : Rest p (close G w i co h old tok h.st.2.out) none := by
  obtain ⟨s, s1, s2, -⟩ := HushGames.close_snap (E := G) (co := co) (h := h) (old := old) (tok := tok) (os := h.st.2.out) lt; have s1 := l.snaps s1
  obtain ⟨t, al, e, a1, -, a2, a3⟩ := HushGames.close_eq (E := G) (w := w) (i := i) (co := co) (h := h) (old := old) (tok := tok) (os := h.st.2.out); rw [e] at l ⊢
  have tp : At w (L.prog.tip h.st) fun _ => True := by
    cases c : h.st.2.s.core; exact ⟨[], r.ci.sfx _ r.ci.best [] nil_suffix, by show _ = L.up _; rw [c]; exact Λ.C.gen.symm, trivial⟩; exact tip_kv (kv_mem c) ▸ (m.key _ (kv_mem c)).2.1
  have q1 : Eqv w { w with hosts := w.hosts.set i t, alarm := al } := ⟨by simp, fun _ => id, a1 (by obtain ⟨c, c1, c2, -⟩ := tp; rw [← c2, HushGames.chain_eq Λ.uq wi.ch c1]; rfl)⟩
  have w1 : WInv U G { w with hosts := w.hosts.set i t, alarm := al } := ⟨wi.rc, wi.un, wi.ac, wi.ch, wi.wf⟩
  have gt : ∀ k ∈ h.st.2.s.sig.kv, k.2.2.1 ≠ 0 → Gots w t.gots h.st.2.s.sig k.2.2.2 ∧ ∃ y ∈ t.got, (L.up k.2.1.tip, y) ∈ t.gots := fun k u n => by
    obtain ⟨b1, c, c1, c2, b, b2, b3⟩ := (m.key k u).2.2 n; rw [show t.gots = _ from (congrArg HE.gots a2 :), tip_kv u]; rw [tip_kv u, ← c2, HushGames.chain_eq Λ.uq wi.ch c1, if_pos (by simp only [Option.bind_some, Option.mem_def.1 b2, Option.any_some, contains_iff_mem]; exact b3), c2] at a3
    have old : Gots w (if h.shown.isSome then h.gots else []) h.st.2.s.sig k.2.2.2 := by cases y : h.shown; exact nofun; obtain ⟨_, y1, -, y2, -⟩ := m.shown _ y; cases u.symm.trans y1; exact y2
    cases y : Option.filter _ (h.gots.lookup (L.up k.2.1.tip)) <;> rw [y] at a3 <;> rw [a3] <;> refine ⟨fun x v => (mem_cons.1 v).elim (fun v => v ▸ ?_) (old x), _, rfl, mem_cons_self⟩
    · exact ⟨c, c1, c2, (m.view Λ wi u c1 c2).2.1 ▸ mx_ge u, fun _ => b1⟩
    · have y := Option.filter_eq_some_iff.1 y; rw [if_pos y.2] at old; exact old _ (look y.1)
  have k := (p.eqv q1).2 (a2 ▸ k _ _ : p.K w t.e V _); clear a1 a3 e
  obtain ⟨own, grp, born, upto, st, ln, armed, last, got, ok', began, heard, gots, _, shown, _⟩ := t; simp only [HushGames.Host.e, HE.mk.injEq] at a2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -, -, rfl, -, rfl, rfl, -, rfl, -⟩ := a2
  have q2 (u : World L.prog) : Eqv u { u with snaps := u.snaps ++ u.hosts[i]?.toList, files := u.files ++ (L.prog.disk h.st).1 } := ⟨by simp, subset_append_left .., fun _ => .inl⟩
  have l1 := (q2 _).le.trans l
  obtain ⟨r', t, ht, rt, st⟩ := emits_hot Λ (co := co) (x := x) h.st.2.out (r.to Λ q1.le wi w1 (r.ci.of rfl rfl) rfl (fun _ => .inl) ((p.eqv q1).1 r.gl)
      (fun y u => (mem_append.1 u).elim (fun u => (mem_or_eq_of_mem_set u).imp (⟨y, mem_append_left _ ·, rfl⟩) fun q => by rw [q]; exact ok) fun u => .inl ⟨y, mem_append_right _ u, rfl⟩)
      fun y u => ⟨y, rfl, u.imp_right fun ⟨j, n, u⟩ => ⟨j, n, by rwa [getElem?_set_ne (i := i) (j := j) fun q => n (q ▸ rfl)] at u⟩⟩)
    ⟨fin, w1, r.ci.of rfl rfl, getElem?_set_self lt, StepOrder.le Λ q1.le wi w1 ⟨⟨o.cfg, o.own, o.heard, o.last⟩, s2.1 ▸ (fin.ins.st s s1).1, m.to ⟨rfl, rfl⟩ (fun _ => id) (Nat.le_refl _) (fun o u => ⟨o, u, Nat.le_refl _⟩)
      fun y u => let ⟨k, a, b, _, c⟩ := m.shown y u; ⟨k, a, b, (gt k a b).1, c⟩⟩, (HushGames.emits_fm ..).le.trans l1, ⟨s, s1, s2.2⟩, gt⟩ l1 (fun _ u => l.snaps (mem_append_right _ (Option.mem_toList.2 u))) (fun y u => (f y u).le Λ q1.le rfl wi w1 (by exact rfl) (by exact .inl rfl)) ac k
  suffices ∀ u, Rest p u (some i) → Hot S U G p.Z u i t V → p.R u t.e V → Rest p { u with snaps := u.snaps ++ u.hosts[i]?.toList, files := u.files ++ (L.prog.disk h.st).1 } none from this _ r' ht rt
  clear r' ht rt; intro u r' ht rt; have q2 := q2 u; have st : h.st = t.e.st := st.symm
  have w2 : WInv U G { u with snaps := u.snaps ++ u.hosts[i]?.toList, files := u.files ++ (L.prog.disk h.st).1 } := ⟨ht.wi.rc, ht.wi.un, ht.wi.ac, ht.wi.ch, ht.wi.wf⟩
  have all (y) (a : y ∈ u.snaps ∨ ∃ j : Nat, u.hosts[j]? = some y) : ∃ V, J S U G u y.e V ∧ p.R u y.e V := a.elim (r'.hosts y <| .inl ·) fun ⟨j, a⟩ => by
    by_cases q : j = i; subst q; cases ht.at'.symm.trans a; exact ⟨V, ht.j, rt⟩; exact r'.hosts y (.inr ⟨j, fun b => q (Option.some.inj b), a⟩)
  refine ⟨r'.ci.of rfl rfl, fun y a => ((mem_append.1 a).elim (r'.files y) fun a => ⟨disk_ok Λ ht.j y (st ▸ a), p.disk ht.j rt y (st ▸ a)⟩).imp (·.le q2.le) (p.fle q2.le), r'.vlt, (p.eqv q2).1 r'.gl,
    fun y a => r'.ok y (by simp only [mem_append, Option.mem_toList] at a ⊢; exact a.elim .inl (·.elim .inr (.inl <| mem_of_getElem? ·))), fun y a => ?_⟩
  exact (all y (a.elim (fun a => (mem_append.1 a).imp_right (⟨i, Option.mem_toList.1 ·⟩)) fun ⟨j, _, a⟩ => .inr ⟨j, a⟩)).imp fun _ a => ⟨a.1.le Λ q2.le ht.wi w2, p.rle q2.le ht.wi w2 a.2⟩
omit Λ in
theorem Rest.but {i} (r : Rest p w none) : Rest p w i := ⟨r.ci, r.files, r.vlt, r.gl, r.ok, fun h u => r.hosts h (u.imp_right fun ⟨j, _, u⟩ => ⟨j, nofun, u⟩)⟩
theorem feed_rest {i co x h} (r : Rest p w none) (wi : WInv U G w) (a : w.hosts[i]? = some h) (pre : Pre G w h x) (uc : U.word co) (on : HushGames.PlugPrims.Once p.A w x) (l : Le (HushGames.feed G i co w x) p.Z) (fin : HushGames.Fin U G p.Z) : Rest p (HushGames.feed G i co w x) none := by
  have lw := (HushGames.feed_fm i co w x).le.trans l; obtain ⟨b, bk, e⟩ := HushGames.feed_eq (E := G) (co := co) (x := x) a; rw [e] at l ⊢; obtain ⟨V, j, rj⟩ := r.hosts h (.inr ⟨i, nofun, a⟩)
  have lt := (List.getElem?_eq_some_iff.1 a).1; obtain ⟨s, s1, s2, s3⟩ := HushGames.close_snap (E := G) (co := co) lt; have s1 := l.snaps s1; have us := fin.ins.st s s1
  have ok : (∀ o ∈ h.ok, ∃ o' ∈ b.ok, o ≤ o') ∧ ∀ o ∈ b.ok, o ≤ w.now := by
    have := r.ok h (mem_append_left _ (mem_of_getElem? a)); rw [bk.ok]; split; exact ⟨fun o u => ⟨_, rfl, this o u⟩, by simp⟩; exact ⟨fun o u => ⟨o, u, Nat.le_refl _⟩, this⟩
  have b1 : b.own = h.own ∧ b.grp = h.grp ∧ b.born = h.born := ⟨(congrArg HE.own bk.e :), (congrArg HE.grp bk.e :), (congrArg HE.born bk.e :)⟩; have b2 : b.e.last = w.now := (congrArg HE.last bk.e :)
  have own : Own G w b.e h.st.1 := by
    rw [bk.e]; refine ⟨j.own.cfg, j.own.own, fun y u => (mem_append.1 (bk.heard ▸ u)).elim (fun u => ?_) (j.own.heard y), Nat.le_refl _⟩
    split at u; rotate_left; cases u; simp only [Pre, HushGames.heardOk, Bool.and_eq_true, all_eq_true, any_eq_true, Option.any_eq_true, beq_iff_eq] at pre
    obtain ⟨c, c1, t, c2, c3⟩ := pre.1 y u; cases c <;> cases c2; exact ⟨_, _, c1, c3⟩
  have m := j.m.to (e' := b.e) ⟨b1.1, b1.2.1⟩ (show _ ⊆ b.heard from bk.heard ▸ subset_append_right ..) (b2 ▸ j.own.last) ok.1 (by rw [bk.e]; exact j.m.shown)
  have cx : Cx U G w b.e { h.st.2 with out := [] } x (L.dn co) := ⟨wi, r.ci, (fin.ins.le lw).act, own, b2, rfl, ⟨h.st.2, j.u, rfl, rfl⟩, by have := us.1; rw [s2.1] at this; exact this,
    fun q => by subst q; exact ⟨us.2 _ _ _ _ _ _ (s3 _ rfl), show _ ⊆ b.heard from bk.heard ▸ subset_append_left ..⟩, fun q => by subst q; exact pre.1, fun q => by
      subst q; rw [bk.e]; rcases pre with ⟨t, t1, rfl, t2, t3⟩ | ⟨-, t1, t2⟩; rotate_left; exact ⟨fun _ u => (nomatch t1.symm.trans u), t2⟩
      obtain ⟨_, y, y1, y2, -⟩ := wi.rc _ (mem_map_of_mem t1) _ t2; exact ⟨fun _ u => ⟨y, t.id, mem_map.2 ⟨t, t1, by rw [HushGames.Rec.ess, t2, t3.trans u, show t.scr = _ from y2]; rfl⟩⟩, HushGames.sigOk_ans t1 t2⟩,
    fun q => by subst q; exact bk.ok, (Λ.C.ud co).symm ▸ uc⟩
  obtain ⟨V', m', f, k⟩ := p.step on lw fin ⟨s, s1, s2.2.1.trans b1.1, s2.2.2.1.trans b1.2.1, s2.2.2.2.trans b1.2.2⟩ r.gl j rj pre bk cx ⟨m.inv, m.nil, m.fs, m.key, m.hs, m.seen, m.ok, m.top, m.found, m.shown, m.cd, m.via⟩
  exact close_rest Λ (h := { b with st := _ }) r.but wi lt l fin ⟨own.cfg, own.own, own.heard, own.last⟩ (m'.to ⟨rfl, rfl⟩ (fun _ => id) (Nat.le_refl _) (fun o u => ⟨o, u, Nat.le_refl _⟩) m'.shown) ok.2
    (fun y u => (f y u).le Λ (.refl w) rfl wi wi (by exact rfl) (by exact .inl rfl)) (fun _ _ _ _ q => cx.act (Option.some.inj q)) k
omit Λ in
theorem found_eq {c : Ctx E} {s : State E} (a : s.seen = c.now) (n : E.n ≠ 1) (r : s.en.ros = none) (b : s.beat = 0) :
    step c s (.user .found) = ({ s with found := true, parts := [], beat := c.now + E.gap / 2 }, toAll .leaf ++ [.timer (c.now + E.gap / 2)]) := by
  unfold step; rw [if_neg (by omega)]; cases s; cases a; cases b; simp only [act, user, if_neg n, R.then] at r ⊢; simp [r]
theorem boot_m {fs a r} (wi : WInv U G w) (ci : CI w) (o : Own G w e g) (sh : e.shown = none) (f : ∀ y ∈ fs, FOk S U G w y) (ro : ∀ x ∈ r, ∃ y ∈ e.g G, ∃ k ∈ y.key w, N.avk k = N.avk (N.many (Prod.fst x))) :
    ∃ h : Host L g, L.prog.boot g fs a r = (⟨g, h⟩, h.out) ∧ M S U G w e h [] ∧ (∀ y ∈ h.out, Fact U G w e none h y) ∧ h.s.core = none ∧ h.s.misc.1 = 0 ∧ h.s.cards = [] ∧ h.fs = fs := by
  refine ⟨_, rfl, ?_⟩; generalize hf : Option.map _ (Option.filter _ r) = file
  have n : 0 < (L.env g).n ∧ (g.grp.isSome = true → (L.env g).n ≠ 1) := by
    have c := o.cfg; have t := wi.wf; simp only [HushGames.Env.wf, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at t; unfold HE.cfg at c
    cases x : e.g G <;> rw [x] at c <;> subst c; exact ⟨Nat.one_pos, nofun⟩; have := (t.2 _ (e.mem x)).1.2; exact ⟨Nat.lt_of_succ_lt this, fun _ => Nat.ne_of_gt this⟩
  have i0 : Inv (TU S U g) (XO S U G w e g) (start (E := L.env g) (L.load g fs) file).1 [] :=
    ⟨⟨nofun, nofun, fun k u d m => by
        obtain ⟨t, y, y1, rfl, y2, -⟩ := load_ok Λ f (ci.sfx _ ci.best [] nil_suffix) u d m; rw [y2]; exact ⟨t.1, (f y y1).fn.1, (f y y1).fn.2, (f y y1).fine⟩,
      fun _ => id, .nil, nofun, fun _ => nofun, fun _ => nofun, fun x u => .inl (by
        subst hf; obtain ⟨y, t, rfl⟩ := Option.map_eq_some_iff.1 u; obtain ⟨t, t'⟩ := Option.filter_eq_some_iff.1 t; show ∃ _, _; rw [of_decide_eq_true t']; exact ro y t), nofun, fun _ => nofun⟩, nofun, nofun, nofun⟩
  have fin (b c : Host L g) (os) (em : Emits (TU S U g) (XO S U G w e g) b [] os c) (s : b.s.sig = (start (E := L.env g) (L.load g fs) file).1.sig) (t : b.s.misc.1 = 0 ∧ b.s.seen = 0 ∧ b.s.beat = b.s.beat ∧ (b.s.found = true → (L.env g).n ≠ 1))
      (u : b.fs = fs ∧ b.via = [] ∧ b.hs = []) (x : ∀ y ∈ b.out, ∃ m r, y = .ask m 0 (g.grp, r) ∧ Req.key r ∧ m < (L.env g).n ∨ Dull y) (q : ∀ o ∈ os, o = .ones ∨ (∃ m < (L.env g).n, o = .leaf m ∨ ∃ r, o = .enrol m r) ∨ ∃ t, o = .timer t) :
      (M S U G w e c [] ∧ (∀ y ∈ c.out, Fact U G w e none c y) ∧ c.s.core = none ∧ c.s.misc.1 = 0 ∧ c.s.cards = [] ∧ c.fs = fs) ∧ ∀ y ∈ c.out, ∃ m r, y = .ask m 0 (g.grp, r) ∧ Req.key r ∧ m < (L.env g).n ∨ Dull y := by
    obtain ⟨j, sm, l, eo, gn, -⟩ := em; have s := sm.sig.trans s; have kv : c.s.sig.kv = none := (congrArg Sig.kv s :); have mi := sm.misc; simp only [State.misc, Prod.mk.injEq] at mi t
    have z : ∀ y ∈ c.out, ∃ m r, y = .ask m 0 (g.grp, r) ∧ Req.key r ∧ m < (L.env g).n ∨ Dull y := fun y v => (mem_append.1 (eo ▸ v)).elim (x y) fun v => by
      obtain ⟨o, v, gn⟩ := gn y v; rcases q o v with rfl | ⟨m, lt, rfl | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩ <;> cases gn <;> first | exact ⟨0, .leaf, .inr ‹_›⟩ | exact ⟨_, _, .inl ⟨rfl, trivial, lt⟩⟩ | exact ⟨_, _, .inl ⟨rfl, trivial, n.1⟩⟩
    refine ⟨⟨⟨j, fun _ => ⟨rfl, map_eq_nil_iff.1 ((congrArg Sig.pl s :)), ((congrArg Sig.load s :)).trans (by rw [sm.rest.1, u.1]; rfl)⟩, by rw [sm.rest.1, u.1]; exact f, kv ▸ nofun, by simp [sm.rest, u], by omega,
      (absurd ((congrArg Sig.ok s :)) ·), kv ▸ nofun, fun v => t.2.2.2 (mi.2.2.2.2.1 ▸ v), sh ▸ nofun, Cd.start.of s, by simp [sm.rest, u]⟩, fun y v => ?_, kv_none.1 kv, mi.1.trans t.1, (congrArg Sig.cards s :), sm.rest.1.trans u.1⟩, z⟩
    obtain ⟨_, _, ⟨rfl, y1, y2⟩ | d⟩ := z y v; exact .key y1 y2 sh (kv ▸ nofun) nofun; exact .dull d
  have e1 := emits_ok (now := 0) (co := E.gen) (a := (L.ora · [] [] [])) (start (E := L.env g) (L.load g fs) file).2 (h := { s := _, e := L.boot g.born a, fs }) i0 rfl
  have f1 := fin _ _ _ e1 rfl ⟨rfl, rfl, rfl, nofun⟩ ⟨rfl, rfl, rfl⟩ nofun fun o u => by
    simp only [start] at u; split at u; exact .inl (mem_singleton.1 u); obtain ⟨_, -, u⟩ := mem_flatMap.1 u; obtain ⟨m, t, rfl⟩ := mem_map.1 u; exact .inr (.inl ⟨m, mem_range.1 t, .inr ⟨_, rfl⟩⟩)
  split; rotate_left; exact f1.1
  rename_i t; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at t; obtain ⟨rfl, t⟩ := t; subst hf; have n1 := n.2 t
  have : (start (E := L.env g) (L.load g fs) none).2 = [] := if_neg n1
  simp only [Option.filter_none, Option.map_none, this, foldl_nil] at i0 ⊢; unfold Host.run; rw [found_eq (by rfl) n1 rfl rfl]
  exact And.left (fin _ _ _ (emits_ok _ (by exact i0.of rfl rfl rfl nof) (by rfl)) (by rfl) (by exact ⟨rfl, rfl, rfl, fun _ => n1⟩) (by exact ⟨rfl, rfl, rfl⟩) (by exact nof) fun o u => by exact .inr ((mem_append.1 u).imp
    (fun u => by obtain ⟨m, t, rfl⟩ := mem_map.1 u; exact ⟨m, mem_range.1 t, .inl rfl⟩) (⟨_, mem_singleton.1 ·⟩)))
theorem boot_rest {i own grp born upto src adv ro on co} (r : Rest p w none) (wi : WInv U G w) (a : HushGames.move G w (.boot i own grp born upto src adv ro on co) = some v) (l : Le v p.Z) (fin : HushGames.Fin U G p.Z) : Rest p v none := by
  simp only [HushGames.move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, HushGames.grd, Bool.and_eq_true, decide_eq_true_eq] at a; obtain ⟨_, gd, rfl⟩ := a
  generalize hh : HushGames.Host.mk .. = h at l ⊢; obtain ⟨p1, p2, -⟩ := HushGames.put_at (E := G) (h := h) gd.1.1; have lt := (List.getElem?_eq_some_iff.1 p1).1
  have q : Eqv w (HushGames.put w i h) := ⟨⟨rfl, rfl, rfl, rfl, HushGames.put_e, rfl, rfl⟩, fun _ => id, fun _ => .inl⟩
  have w1 := (HushGames.fr_put.st (fin.ins.le ((HushGames.close_fm (h := h) p1 rfl).le.trans l)).rq').2.1 wi
  have r1 : Rest p (HushGames.put w i h) (some i) := r.to Λ q.le wi w1 (r.ci.of rfl rfl) rfl (fun _ => .inl) ((p.eqv q).1 r.gl)
    (fun y u => (mem_append.1 u).elim (fun u => (p2 y u).symm.imp (⟨y, mem_append_left _ ·, rfl⟩) fun t => by subst t hh; exact nofun) fun u => .inl ⟨y, mem_append_right _ u, rfl⟩)
    fun y u => ⟨y, rfl, u.imp_right fun ⟨j, n, u⟩ => ⟨j, nofun, by
      have n : i ≠ j := fun t => n (t ▸ rfl); simp only [HushGames.put] at u; split at u; rwa [getElem?_set_ne n] at u
      rwa [getElem?_append_left (by have := (List.getElem?_eq_some_iff.1 u).1; simp at this; omega)] at u⟩⟩
  obtain ⟨s, s1, s2, -⟩ := HushGames.close_snap (E := G) (co := co) lt; have us := (fin.ins.st s (l.snaps s1)).1; rw [s2.1] at us; clear s1 s2 p2 p1
  generalize hs : src.getLeft?.bind (w.snaps[·]?) = sn at *; generalize hf : Option.getD (α := List L.prog.File) _ _ = fs at *; generalize hr : HOrElse.hOrElse (α := Option (N.Ro × Bool)) _ _ = ro' at *
  have sj (s) (u : s ∈ sn) := r1.hosts s (.inl (by subst hs; obtain ⟨_, -, u⟩ := Option.bind_eq_some_iff.1 u; exact mem_of_getElem? u))
  have ff : ∀ f ∈ fs, FOk S U G (HushGames.put w i h) f ∧ p.F (HushGames.put w i h) f := fun f u => by
    subst hf; cases sn; (obtain ⟨_, -, u⟩ := mem_filterMap.1 u; exact r1.files f (mem_of_getElem? u)); obtain ⟨V, a, b⟩ := sj _ rfl; exact ⟨disk_ok Λ a f u, p.disk a b f u⟩
  have o : Own G (HushGames.put w i h) h.e (h.e.cfg G) := by
    subst hh; refine ⟨rfl, ⟨gd.1.2, fun t => ?_⟩, nofun, Nat.le_refl _⟩; have := gd.2; cases grp; cases t; simpa [HE.g, HushGames.Host.e, Option.any_eq_true] using this
  obtain ⟨t, e, m, f, t1, t2, t3, t4⟩ := boot_m Λ (fs := fs) (r := ro') (a := (adv.getD ((sn.map (L.prog.disk ·.st)).map (·.2))).getD L.prog.adv0) w1 r1.ci o (by subst hh; rfl) (fun y u => (ff y u).1) fun x u => by
    have gh : h.e.g G = grp.bind (G.grps[·]?) := by subst hh; rfl
    subst hr; rw [gh]; simp only [Option.mem_def, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.filter_eq_some_iff, Option.any_eq_true, beq_iff_eq] at u
    rcases u with ⟨y, ⟨j, rfl, u⟩, rfl⟩ | ⟨-, y, ⟨-, k, ⟨x, u1, u2⟩, u3⟩, rfl⟩
    · obtain ⟨x, a, -⟩ := o.own.2 (by subst hh; rfl); rw [gh] at a; exact ⟨x, a, _, r1.vlt ((own, j), y) (by obtain ⟨_, _, u, -⟩ := lookup_eq_some_iff.1 u; simp [HushGames.put, u]) x a, rfl⟩
    · have u1 := Option.bind_eq_some_iff.2 u1; exact ⟨x, u1, k, HushGames.key_mono Λ.A wi w1 q.le.ap (h.e.mem (gh ▸ u1)) u2, u3⟩
  have st : h.st = ⟨_, t⟩ := by subst hh; exact congrArg (·.1) e
  have ln : h.armed = [] ∧ h.shown = none ∧ h.ok = none ∧ (h.e.know = [] ∧ h.e.stop = [] ∧ h.e.sig = [] ∧ (h.e.mix = false → fs = []) ∨ ∃ s ∈ sn, (h.e.own, h.e.grp, h.e.born, h.e.know, h.e.stop, h.e.sig, h.e.nay, h.e.mix) = (s.e.own, s.e.grp, s.e.born, s.e.know, s.e.stop, s.e.sig, s.e.nay, s.e.mix)) := by
    subst hh; refine ⟨rfl, rfl, rfl, ?_⟩; dsimp only [HushGames.Host.e]; cases y : Option.filter _ sn; exact .inl ⟨rfl, rfl, rfl, by simp⟩
    obtain ⟨y, y'⟩ := Option.filter_eq_some_iff.1 y; simp only [Bool.and_eq_true, beq_iff_eq] at y'; exact .inr ⟨_, y, by simp [y']⟩
  generalize ho : Prod.snd (L.prog.boot ..) = os at l ⊢; have eo : os = h.st.2.out := by subst hh ho; rfl
  clear ho; subst eo; clear hh e; generalize h.e.cfg G = g at *; obtain ⟨_, _, _, _, _⟩ := h; cases st
  exact close_rest Λ (x := none) r1 w1 lt l fin o m (ln.2.2.1 ▸ nofun) f nofun (p.boot w1 ⟨o, us, m⟩ r1.gl t1 t2 t3 (congrArg (map _) ln.1) ln.2.1 (fun y u => (ff y (t4 ▸ u)).2) f
    (ln.2.2.2.imp (t4 ▸ id) fun ⟨s, u, y⟩ => let ⟨V, a, b⟩ := sj s u; ⟨s.e, V, a, b, t4.trans (by subst hf; cases u; rfl), y⟩))
theorem Plug.rest (f : G.wf = true) (fin : HushGames.Fin U G p.Z) (a : HushGames.PlugPrims.Play U G p.A w) : Le w p.Z → Rest p w none := a.ind (I := fun w => Le w p.Z → Rest p w none) f (fun _ => ⟨.nil, nof, nof, p.nil, nof, fun _ u => u.elim (nomatch ·) fun ⟨_, _, u⟩ => nomatch u⟩) fun w v r wi pq l => by
  have pr := pq.to
  have r := r (pr.le.trans l)
  have wv := pr.winv (fin.ins.le l) wi; have ci := pr.ci Λ.uq wi.ch r.ci; have pl := pr.le; have pr' := pr
  cases pq with
  | soft a lv => exact r.soft Λ pl wi wv ci a.same.2.2.2.1 a.vault (p.soft lv a wi wv r.gl) a.same.2.2.1 a.hosts
  | feed a b c o => exact feed_rest Λ r wi a b c o l fin | boot a => exact boot_rest Λ r wi a l fin
  | @answer k co no c => obtain ⟨a, b, -⟩ := HushGames.answer_eq (E := G) (w := w) (k := k) (co := co) (no := no); generalize hv : HushGames.answer G w k co no = v at a b pl wv ci ⊢; exact r.soft Λ pl wi wv ci a.2.2.2.2.1 (by rw [a.2.2.2.2.2.2.1]; exact fun _ => id) (hv ▸ p.answer c wi l fin r.gl) a.2.2.2.1 (HushGames.hosts_e b)
  | @mine x y _ _ c u o sg d =>
    obtain ⟨a, b⟩ := HushGames.mine_e (E := G) (w := w) (c := x) (b := y); exact r.soft Λ pl wi wv ci a.2.2.2.2.1 (by rw [a.2.2.2.2.2.2.1]; exact fun _ => id)
      (p.mine pr' ⟨_, _, u, o, sg⟩ c ⟨⟨_, _, u, o⟩, wi.ch _ c⟩ (fun e m => HushGames.under_sfx Λ.uq (U.ch_drop _ (wi.ch e m)) (wi.ch _ c) (d e m)) wi r.ci l fin r.gl) a.2.2.2.1 (HushGames.hosts_e b)
theorem Plug.play (p : Plug S U G) (f : G.wf = true) (a : HushGames.PlugPrims.Play U G p.A p.Z) : p.Gl p.Z := a.to.fin.elim (· ▸ p.nil) fun n => (Plug.rest Λ f n a (.refl _)).gl
end LedgerRules.ConsentProgram.PlugPlay
