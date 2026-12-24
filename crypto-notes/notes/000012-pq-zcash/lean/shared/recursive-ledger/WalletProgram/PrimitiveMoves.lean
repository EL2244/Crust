import WalletProgram.PlayInduction
/-! Every move is a sequence of primitive changes. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w v : World P}
attribute [local irreducible] close feed emit answer mine
variable (U E) in
inductive Prims : World P → World P → Prop
  | refl : ∀ {w}, Prims w w | snoc : ∀ {w v u}, Prims w v → Prim U E v u → Prims w u
theorem Prims.trans {u} (a : Prims U E w v) (b : Prims U E v u) : Prims U E w u := by induction b with | refl => exact a | snoc _ p i => exact i.snoc p
theorem Prims.le (a : Prims U E w v) : Le w v := by induction a with | refl => exact .refl _ | snoc _ p i => exact i.trans p.le
variable (U E) in
def Go (w v : World P) : Prop := Prims U E w v ∧ (v.hosts.map (fun h => (h.own, h.grp)) = w.hosts.map fun h => (h.own, h.grp)) ∧ (Who E w → Who E v)
theorem Go.refl : Go U E w w := ⟨.refl, rfl, id⟩
theorem Go.trans {u} (a : Go U E w v) (b : Go U E v u) : Go U E w u := ⟨a.1.trans b.1, b.2.1.trans a.2.1, b.2.2 ∘ a.2.2⟩
theorem Fm.who {i} (f : Fm E i w v) (a : Who E w) : Who E v := fun r m => by
  obtain ⟨l, e, p⟩ := f.recs; rw [f.same.2.2.2]
  have z : (∃ h ∈ w.hosts[r.h]?, r.who = h.who E r.m) → ∃ h ∈ v.hosts[r.h]?, r.who = h.who E r.m := fun ⟨h, x, y⟩ => let ⟨g, s, t⟩ := who_og (E := E) f.og.symm x; ⟨g, s, t ▸ y⟩
  rcases mem_append.1 (e ▸ m) with m | m; exact (a r m).imp_right fun b x y => z (b x y); exact ⟨(p r m).1.2, fun _ _ => z ((p r m).1.1 ▸ (p r m).2)⟩
theorem Go.feed {u i co x} (a : Go U E u w) (h : ∀ g ∈ w.hosts[i]?, Pre E w g x := by exact fun _ _ => trivial) (c : U.word co := by assumption) : Go U E u (feed E i co w x) := by
  cases e : w.hosts[i]?; (have : LedgerRules.HushGames.feed E i co w x = w := by unfold LedgerRules.HushGames.feed; rw [e]); rwa [this]
  exact a.trans ⟨.snoc .refl (.feed e (h _ e) c), (feed_fm ..).og, (feed_fm ..).who⟩
theorem who_e (o : v.hosts.map (·.e) = w.hosts.map (·.e)) (n : w.acts.length ≤ v.acts.length) (r : ∀ x ∈ v.recs, x.lie = true ∧ x.use = false ∨ ∃ y ∈ w.recs, y.le x ∧ (x.back = false → y.back = false)) (a : Who E w) : Who E v := fun x m => by
  rcases r x m with z | ⟨y, u, z, b⟩; exact ⟨fun t => (nomatch z.2.symm.trans t), fun t => nomatch z.1.symm.trans t⟩
  rw [show x.h = y.h from congrArg (·.h) z.1, show x.m = y.m from congrArg (·.m) z.1, show x.id = y.id from congrArg (·.id) z.1, show x.who = y.who from congrArg (·.who) z.1, show x.lie = y.lie from congrArg (·.lie) z.1, show x.use = y.use from congrArg (·.use) z.1]
  refine (a y u).imp (fun p q => Nat.lt_of_lt_of_le (p q) n) fun p s t => ?_; obtain ⟨h, j, k⟩ := p s (b t); obtain ⟨g, s, t⟩ := who_og (E := E) (og_e o).symm j; exact ⟨g, s, t ▸ k⟩
theorem Go.answer {u k co no} (a : Go U E u w) (c : U.word co) : Go U E u (answer E w k co no) := by
  obtain ⟨x, o, -, b⟩ := answer_eq (E := E) (w := w) (k := k) (co := co) (no := no)
  refine a.trans ⟨.snoc .refl (.answer c), og_e o, who_e o (by simp [x]) fun r m => .inr ?_⟩
  rcases b with ⟨b, -⟩ | ⟨s, _, _, _, _, y, z, b⟩ <;> rw [b] at m; exact ⟨r, m, .refl r, id⟩
  rcases mem_or_eq_of_mem_set m with m | rfl; exact ⟨r, m, .refl r, id⟩; exact ⟨s, mem_of_getElem? y, ⟨rfl, (absurd z ·)⟩, id⟩
theorem hosts_e (o : v.hosts.map (·.e) = w.hosts.map (·.e)) : ∀ h ∈ v.hosts, ∃ g ∈ w.hosts ++ w.snaps, g.e = h.e := fun h m => let ⟨g, a, b⟩ := mem_map.1 (o ▸ mem_map_of_mem m); ⟨g, mem_append_left _ a, b⟩
theorem Go.soft {u} (a : Go U E u w) (v) (st : St U E w v := by exact Fr.st .of) (o : v.hosts.map (·.e) = w.hosts.map (·.e) := by rfl) (r : v.recs.map (·.e) = w.recs.map (·.e) := by rfl)
    (b : ∀ x ∈ v.recs, x.back = false → x ∈ w.recs := by exact fun _ m _ => m) (n : w.now ≤ v.now := by exact Nat.le_refl _) (c : w.acts <+: v.acts := by exact prefix_rfl) (t : v.vault ⊆ w.vault := by exact fun _ => id)
    (l : ∀ g ∈ v.alarm, g ∈ w.alarm ∨ g = .live := by exact fun _ => .inl) (s : v.chains = w.chains ∧ v.best = w.best ∧ v.snaps = w.snaps ∧ v.files = w.files ∧ v.dead = w.dead := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (lv : .live ∈ v.alarm → .live ∈ w.alarm ∨ Play U E v ∧ v.hosts.all (liveOk E v) = false := by exact .inl) : Go U E u v :=
  a.trans ⟨.snoc .refl (.soft ⟨⟨n, s.1 ▸ prefix_rfl, s.2.2.1 ▸ fun _ => id, c, recs_e r⟩, st, s, hosts_e o, t, ⟨[], by simp [r], nofun⟩, l, lv⟩), og_e o, who_e o c.length_le fun x m => .inr <| by
    cases e : x.back; exact ⟨x, b x m e, .refl x, fun _ => e⟩; obtain ⟨y, p, q⟩ := mem_map.1 (r ▸ mem_map_of_mem m); exact ⟨y, p, ⟨by rw [← q]; rfl, fun _ => q.symm⟩, nofun⟩⟩
theorem arms_e {h : Host P} {f} (a : ∀ x, (f x).e = x.e) : (h.arms f).e = h.e := by simp only [Host.e, Host.arms, map_map, Function.comp_def, a]
theorem reset_e {h : Host P} : h.reset.e = h.e := arms_e (h := h) (f := ({ · with owe := none })) fun _ => rfl
theorem Go.at {u i f} (a : Go U E u w) (h : ∀ x, (f x).e = x.e) : Go U E u (w.at i f) := a.soft _ (o := map_modify' h ..)
theorem go_fold {α} {f : World P → α → World P} {u} : ∀ {l : List α} {w}, (∀ v, ∀ a ∈ l, Go U E u v → Go U E u (f v a)) → Go U E u w → Go U E u (l.foldl f w)
  | [], _, _, a => a | x :: l, w, h, a => go_fold (l := l) (w := f w x) (fun v b m => h v b (mem_cons_of_mem _ m)) (h _ x mem_cons_self a)
theorem go_pass {i h slow co} (c : U.word co) (a : Who E w) : Go U E w (pass E w i h slow co) := by
  unfold pass; extract_lets w1 nw net w2 w3 w5 w4
  have n (v y) (g : Go U E w v) : Go U E w (net v y) := by unfold net; split; exact g.feed fun _ _ => ‹_›; exact g
  have g1 : Go U E w w1 := by unfold w1; split; exact .refl; exact Go.refl.at fun x => arms_e (h := x) (f := fun a => { a with t0 := w.best.length, owe := a.owe.filter fun _ => w.now ≤ x.beat + N.gap }) fun _ => rfl
  have g2 : Go U E w w2 := go_fold (fun v y _ => n v y) (n _ _ (g1.at fun _ => rfl))
  have g3 : Go U E w2 w3 := go_fold (fun v (r, k) m g => by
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
  have g4 : Go U E w w4 := by unfold w4; split; exact (g2.trans g3).feed; exact ((g2.trans g3).feed (co := co)).feed
  exact ((g4.feed (co := co)).feed (co := co)).at fun _ => by split <;> rfl
theorem prims_move {m} (hs : U.word m.co ∧ ∀ p b t, m = .mine p b t → ∀ c ∈ w.chain p, U.blk c b t) (a : Who E w) (h : move E w m = some v) : Prims U E w v ∧ Who E v := by
  have go (g : Go U E w v) : Prims U E w v ∧ Who E v := ⟨g.1, g.2.2 a⟩; have h0 := h; have hc := hs.1
  cases m <;> simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some, grd, Bool.and_eq_true] at h
  case boot => refine ⟨.snoc .refl (.boot h0), ?_⟩; obtain ⟨g, _, _, _, l, rfl⟩ := boot_inv h0; exact (close_fm (h := g) (put_at (E := E) (h := g) l).1 rfl).who ((put_at l).2.2 a)
  case image =>
    obtain ⟨s, x, rfl⟩ := h; obtain ⟨x, l⟩ := Option.filter_eq_some_iff.1 x; have p := put_at (E := E) (h := { s.reset with gets := [], on := [] }) (of_decide_eq_true l)
    exact ⟨.snoc .refl (.soft ⟨put_le, fr_put.st, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun g m => (p.2.1 g m).elim (fun e => ⟨s, mem_append_right _ (mem_of_getElem? x), e ▸ reset_e.symm⟩) fun m => ⟨g, mem_append_left _ m, rfl⟩,
      fun _ => id, ⟨[], by simp [put_e], nofun⟩, fun _ => .inl, .inl⟩), p.2.2 a⟩
  case mine =>
    obtain ⟨c, x, s, y, _, g, rfl⟩ := h; have e := mine_e (E := E) (w := w) (c := c) (b := ‹_›)
    exact ⟨.snoc .refl (.mine (mem_of_find?_eq_some x) (hs.2 _ _ _ rfl c x) y g.1.1.1.1 (all_eq_true.1 g.1.2) (by simpa using g.2)), who_e e.2 (by simp [e.1]) (fun r m => .inr ⟨r, e.1.2.2.2.2.2.2.2.2 ▸ m, .refl r, id⟩) a⟩
  case lie =>
    subst h; refine ⟨.snoc .refl (.soft ⟨⟨Nat.le_refl _, prefix_rfl, fun _ => id, prefix_rfl, recs_app⟩, (fr0.add rfl).st, ⟨rfl, rfl, rfl, rfl, rfl⟩, hosts_e rfl, fun _ => id, ⟨_, map_append, by simp [Rec.e]⟩, fun _ => .inl, .inl⟩),
      who_e (w := w) rfl (Nat.le_refl _) (fun r m => (mem_append.1 m).symm.imp (fun m => by cases mem_singleton.1 m; exact ⟨rfl, rfl⟩) fun m => ⟨r, m, .refl r, id⟩) a⟩
  case act i b sure _ =>
    obtain ⟨g, u, x, e, _, y, _, z, rfl⟩ := h; apply go
    have p (t : World P) (t1 : t.acts = w.acts ++ b.getLeft?.toList) (t2 : t.recs = w.recs) (t3 : t.chains = w.chains) (t4 : t.hosts = w.hosts) {q r} : ∀ g ∈ t.hosts[i]?, Pre E t g (.act (b.getRight?.getD w.acts.length) x q r) := by
      intro g' u'; rw [t4] at u'; cases u.symm.trans u'; refine ⟨by rw [t1]; cases b; (cases e; exact getElem?_concat_length); exact (congrArg (·[_]?) (append_nil _)).trans e, ?_, y.1.1, fun m n => ?_⟩
      · have := y.2; unfold Host.accs shared Grp.key World.joined at this ⊢; rwa [t2]
      · simp only [World.asked, World.chain, t2, t3] at n z ⊢; cases b
        · simp only [any_eq_false, Bool.and_eq_true, beq_iff_eq]; exact fun r s f => by have := (a r s).1 f.1.1; simp at f; omega
        · simp only [Sum.isLeft, Bool.false_or, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, all_eq_true, Bool.not_eq_true'] at z; obtain ⟨s, -, ⟨⟨-, j⟩, -⟩, k⟩ := z; exact (k m (j ▸ n)).1
    have g1 := (Go.refl (U := U) (E := E)).soft { w with acts := w.acts ++ b.getLeft?.toList } (st_new fun t m => by cases b <;> simp at m; cases e; exact m ▸ y.1.2) (c := prefix_append ..)
    by_cases y : b.isRight = true ∧ sure = true
    · rw [if_pos y]; exact Go.refl.feed (p _ (by cases b; exact nomatch y.1; exact (append_nil _).symm) rfl rfl rfl)
    · rw [if_neg y]; refine (g1.soft (tell E _ _ x)).feed ?_; apply p <;> rfl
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
variable (U E) in
/-- the world at the end of the move -/
structure Fin (z : World P) : Prop where (play : Play U E z) (ins : U.Inp z) (born : ∀ h ∈ z.snaps, bornOk E z h = true)
/-- INDUCTION over plays -/
theorem Play.ind {I : World P → Prop} (f : E.wf = true) (z : I {}) (s : ∀ w v z, I w → WInv U E w → Prim U E w v → Le v z → Fin U E z → I v) (p : Play U E w) : I w := by
  suffices Who E w ∧ I w from this.2
  induction p with
  | nil => exact ⟨nofun, z⟩
  | @cons w m v p t h i =>
    have pv := p.cons t h; obtain ⟨u, x, rfl⟩ := Option.map_eq_some_iff.1 t; obtain ⟨x, bo⟩ := Option.filter_eq_some_iff.1 x; obtain ⟨a, b⟩ := prims_move ⟨h.co, h.blk⟩ i.1 x
    have g : Go U E u (u.ring .live (u.hosts.all (liveOk E u))) := by rw [ring_def]; exact Go.refl.soft _ (by rw [← ring_def]; exact fr0.ring.st) (l := fun g m => (mem_append.1 m).symm.imp_right fun m => by split at m <;> simp_all) (lv := fun m => (mem_append.1 m).symm.imp_right fun m => ⟨ring_def u .. ▸ pv, by split at m; cases m; exact Bool.eq_false_iff.2 ‹_›⟩)
    refine ⟨g.2.2 b, ?_⟩; have a := a.trans g.1; have n : Fin U E _ := ⟨pv, ⟨h.gen, h.rq, h.act, h.st⟩, by rw [ring_def]; exact all_eq_true.1 bo⟩; generalize World.ring .. = z at a n
    suffices ∀ v, Prims U E w v → Le v z → I v ∧ WInv U E v from (this z a (.refl z)).1
    intro v a; induction a with
    | refl => exact fun _ => ⟨i.2, p.winv f⟩
    | snoc _ q j => exact fun e => have j := j (q.le.trans e); ⟨s _ _ z j.1 j.2 q e n, q.winv (n.ins.le e) j.2⟩
end LedgerRules.HushGames
