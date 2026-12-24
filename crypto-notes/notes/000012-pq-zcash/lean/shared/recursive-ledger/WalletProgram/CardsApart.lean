import WalletProgram.FreeFrames
/-! Cards are apart; a member is asked once a word. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
variable {E : Env} {c : Ctx E} {s : State E} {W : List E.I}
def prs (l : List (Out E)) : List (E.I × Nat) := l.filterMap fun | .press m i _ _ => some (i, m) | _ => none
def shs (l : List (Out E)) : List Nat := l.filterMap fun | .shw m .. => some m | _ => none
theorem mem_prs {l : List (Out E)} {i m} : (i, m) ∈ prs l ↔ ∃ x z, .press m i x z ∈ l := mem_filterMap.trans ⟨fun ⟨o, a, b⟩ => by split at b <;> cases b; exact ⟨_, _, a⟩, fun ⟨_, _, a⟩ => ⟨_, a, rfl⟩⟩
def Apart (l : List (Nat × E.Cd)) : Prop := l.Pairwise fun a b => a.1 ≠ b.1 ∨ E.cdAcct a.2 ≠ E.cdAcct b.2
def State.rids (s : State E) := s.pend.map (·.rid)
def State.fix (s : State E) := (s.cards, s.en.seen, s.core.isSome)
theorem upd_rids {q} : (s.upd q).rids = s.rids := by simp only [State.rids, State.upd, map_map]; exact map_congr_left fun x _ => by simp only [Function.comp]; split <;> simp [*]
theorem fix_cd {t : State E} (h : t.fix = s.fix) : t.cards = s.cards := congrArg (·.1) h
theorem flt {α} {l : List α} : l = l.filter fun _ => true := (filter_eq_self.2 fun _ _ => rfl).symm
structure Tr (W : List E.I) (s : State E) (r : R E) : Prop where
  (fix : r.1.fix = s.fix) (rids : r.1.rids = s.rids) (nd : Apart s.cards → (prs r.2).Nodup) (new : ∀ x ∈ prs r.2, x ∉ s.tried ∧ x.1 ∈ W)
  (tr : ∀ x, x ∈ r.1.tried ↔ x ∈ prs r.2 ∨ x ∈ s.tried) (sh : shs r.2 = [])
theorem Tr.of {r : R E} (a : r.1.fix = s.fix) (b : r.1.rids = s.rids) (t : r.1.tried = s.tried) (p : prs r.2 = [] ∧ shs r.2 = []) : Tr W s r :=
  ⟨a, b, fun _ => p.1 ▸ .nil, p.1 ▸ nofun, by simp [t, p.1], p.2⟩
theorem Tr.then {r f} (a : Tr W s r) (b : ∀ s, Tr W s (f s)) : Tr W s (r.then f) := by
  have b := b r.1; have p : prs (r.then f).2 = prs r.2 ++ prs (f r.1).2 := filterMap_append
  refine ⟨b.fix.trans a.fix, b.rids.trans a.rids, fun h => p ▸ nodup_append.2 ⟨a.nd h, b.nd ((fix_cd a.fix).symm ▸ h), fun x u y v e => (b.new y v).1 ((a.tr y).2 (.inl (e ▸ u)))⟩,
    fun x u => (mem_append.1 (p ▸ u)).elim (a.new x) fun u => (b.new x u).imp_left fun n m => n ((a.tr x).2 (.inr m)), fun x => ?_, filterMap_append.trans (by rw [show filterMap _ r.2 = [] from a.sh]; exact b.sh)⟩
  rw [p, mem_append]; exact (b.tr x).trans (by rw [a.tr]; grind)
theorem Tr.each {α} {f : α → State E → R E} {l} (h : ∀ a ∈ l, ∀ s, Tr W s (f a s)) : Tr W s (each l s f) := by
  unfold LedgerRules.ConsentProgram.each; have : Tr W s (s, []) := .of rfl rfl rfl ⟨rfl, rfl⟩; generalize ((s, []) : R E) = r at this
  induction l generalizing r with | nil => exact this | cons a l ih => exact ih (fun b m => h b (mem_cons_of_mem _ m)) _ (this.then (h a mem_cons_self))
theorem Tr.pre {t r} (a : Tr W t r) (x : t.fix = s.fix := by rfl) (y : t.rids = s.rids := by rfl) (z : t.tried = s.tried := by rfl) : Tr W s r :=
  ⟨a.fix.trans x, a.rids.trans y, fun h => a.nd ((fix_cd x).symm ▸ h), z ▸ a.new, z ▸ a.tr, a.sh⟩
theorem on_some {k} (h : s.on c = some k) : s.core = some k := (Option.filter_eq_some_iff.1 h).1
macro "trv" : tactic => `(tactic| (refine Tr.of ?_ ?_ rfl ?_; (first | rfl | simp only [State.fix, State.upd, arm, on_some ‹_›, Option.isSome]); (first | rfl | exact upd_rids); (first | exact ⟨rfl, rfl⟩ | simp [prs, shs, toAll, State.sync])))
theorem form_tr {q f n} : Tr W s (form c s q f n) := by unfold form; dsimp only; repeat' split
                                                        all_goals trv
theorem rot_perm {α} (l : List α) (n) : (l.rotateLeft n).Perm l := by unfold rotateLeft; dsimp only; split; rfl; exact perm_append_comm.trans (by rw [take_append_drop])
theorem poll_tr {q : E.Q} (w : q.rid ∈ W) : Tr W s (poll c s q) := by
  unfold poll; split; trv; dsimp only; generalize e : take .. = l; generalize Env.req E c.a _ q.plan _ = g
  have p : prs (if l.isEmpty then [.ask .press q.rid] else l.zipIdx.map fun x => .press x.1.1 q.rid (g x.1.2) (x.2 = 0)) = l.map fun x => (q.rid, x.1) := by
    split; simp_all [prs]; rw [prs, filterMap_map]; conv => rhs; rw [← zipIdx_map_fst 0 l, map_map, ← filterMap_eq_map]
    rfl
  have m (x) (u : x ∈ l) := mem_filter.1 ((rot_perm ..).subset (mem_of_mem_take (e ▸ u)))
  refine ⟨rfl, upd_rids, fun h => ?_, fun x u => ?_, fun x => by rw [p]; exact mem_append, by dsimp only; split <;> simp [shs]⟩ <;> rw [p] at *
  · have : Apart l := e ▸ (((rot_perm ..).pairwise_iff (by grind)).2 (h.filter _)).sublist (take_sublist ..)
    exact pairwise_map.2 (this.imp_of_mem fun a b n z => by have := m _ a; have := m _ b; grind)
  · obtain ⟨y, v, rfl⟩ := mem_map.1 u; have := m y v; exact ⟨by grind, w⟩
theorem care_tr {q : E.Q} (w : q.rid ∈ W) s : Tr W s (care c q s) := by
  unfold care; dsimp only; repeat' split
  all_goals first | exact form_tr | exact poll_tr w | exact Tr.then (by trv) fun _ => form_tr | trv
theorem fire_tr h s : Tr W s (fire c h s) := by
  unfold fire; dsimp only; repeat' split
  all_goals first | exact form_tr.pre | trv
theorem side_tr {m} : Tr W s (side c s m) := by unfold side; split <;> trv
theorem Tr.then' {r f} (a : Tr W s r) (b : Tr W r.1 (f r.1)) : Tr W s (r.then f) := by
  open Classical in simpa [R.then] using a.then (f := fun t => if t = r.1 then f t else (t, [])) fun t => by split; subst t; exact b; trv
/-- the word that clears tried for file j -/
def Wd (s : State E) (i : In E) (j : E.I) : Prop := (∃ x, ∃ q ∈ s.pend, i = .user (.pay x) ∧ q.rid = j ∧ q.aid = E.aid x) ∨ i = .user (.go .plan j) ∨ i = .user (.go .press j)
structure Tri (s : State E) (i : In E) (r : R E) : Prop where
  (nd : Apart s.cards → (prs r.2).Nodup) (new : ∀ x ∈ prs r.2, x ∈ r.1.tried ∧ (x ∉ s.tried ∨ Wd s i x.1))
  (keep : ∀ x ∈ s.tried, x ∈ r.1.tried ∨ Wd s i x.1 ∨ x.1 ∉ r.1.rids) (back : ∀ x ∈ r.1.tried, x ∈ prs r.2 ∨ x ∈ s.tried)
  sh : shs r.2 = [] ∨ (∃ x, i = .user (.issue x)) ∧ (Apart s.cards → shs r.2 = [E.me])
  cd : r.1.cards.Sublist s.cards ∧ r.1.fix.2 = s.fix.2 ∨ ∃ m d, i = .card m d
theorem Tr.cut {t r i} {p} (a : Tr W t r) (x : t.cards = s.cards ∧ t.fix.2 = s.fix.2 ∨ (∃ m d, i = .card m d) ∧ W = []) (z : t.tried = s.tried.filter p) (h : ∀ x, p x = false → Wd s i x.1 ∨ x.1 ∉ W ∧ x.1 ∉ t.rids) : Tri s i r := by
  have k (y) (u : y ∈ s.tried) : y ∈ t.tried ∨ p y = false := by rw [z, mem_filter]; cases p y <;> simp [u]
  refine ⟨fun n => x.elim (fun x => a.nd (x.1 ▸ n)) fun x => ?_, fun y u => ⟨(a.tr y).2 (.inl u), ?_⟩, fun y u => (k y u).imp ((a.tr y).2 ∘ .inr) fun u => (h y u).imp_right fun u => a.rids ▸ u.2,
    fun y u => ((a.tr y).1 u).imp_right fun u => (mem_filter.1 (z ▸ u)).1, .inl a.sh, x.elim (fun x => .inl ⟨by rw [fix_cd a.fix, x.1]; exact .refl _, (congrArg (·.2) a.fix).trans x.2⟩) fun x => .inr x.1⟩
  · rw [show prs r.2 = [] from eq_nil_iff_forall_not_mem.2 fun y u => by simpa [x.2] using (a.new y u).2]; exact .nil
  · exact Decidable.or_iff_not_imp_left.2 fun n => (h y ((k y (Decidable.not_not.1 n)).resolve_left (a.new y u).1)).resolve_right (·.1 (a.new y u).2)
theorem Tr.tri {t r i} (a : Tr W t r) (x : t.fix = s.fix := by rfl) (z : t.tried = s.tried := by rfl) : Tri s i r :=
  a.cut (p := fun _ => true) (.inl ⟨congrArg (·.1) x, congrArg (·.2) x⟩) (z.trans flt) nofun
theorem Tri.post {r i f} (a : Tri s i r) (b : ∀ t, Tr [] t (f t)) : Tri s i (r.then f) := by
  have b := b r.1; have n : prs (f r.1).2 = [] := eq_nil_iff_forall_not_mem.2 fun y u => nomatch (b.new y u).2
  have p : prs (r.then f).2 = prs r.2 := filterMap_append.trans (by rw [show filterMap _ (f r.1).2 = [] from n]; exact append_nil _)
  have q : shs (r.then f).2 = shs r.2 := filterMap_append.trans (by rw [show filterMap _ (f r.1).2 = [] from b.sh]; exact append_nil _)
  have t (x) : x ∈ (r.then f).1.tried ↔ x ∈ r.1.tried := (b.tr x).trans (by simp [n])
  exact ⟨p ▸ a.nd, fun x u => (a.new x (p ▸ u)).imp_left (t x).2, fun x u => (a.keep x u).imp (t x).2 (.imp_right (b.rids ▸ ·)), fun x u => p ▸ a.back x ((t x).1 u), q ▸ a.sh,
    a.cd.imp_left fun x => ⟨(fix_cd b.fix).symm ▸ x.1, (congrArg (·.2) b.fix).trans x.2⟩⟩
theorem tend_tri {t : State E} {k i o} (h : s.core.isSome = true) (e : t.cards = s.cards ∧ t.en = s.en ∧ t.tried = s.tried) (n : prs o = [] ∧ shs o = []) : Tri s i ((tend c t k).1, o ++ (tend c t k).2) := by
  unfold tend; dsimp only; generalize ht : State.mk .. = u
  have a : Tr u.rids u ((side c u none).then fun s => each s.held s (fire c)) := side_tr.then fun _ => .each fun _ _ => fire_tr _
  have b := (a.then' (f := fun s => each s.pend s (care c)) (.each fun q m => care_tr (a.rids ▸ mem_map_of_mem m))).then (f := bal c) fun _ => .of rfl rfl rfl ⟨rfl, rfl⟩
  subst ht; exact (Tr.then' (r := (_, o)) (f := fun _ => _) (.of rfl rfl rfl n) b).cut (.inl ⟨e.1, by simp [State.fix, e, h]⟩) (by rw [← e.2.2]) fun x u => .inr (and_self_iff.2 (by simpa [State.rids] using u))
theorem pay_tri {k x i} (h : s.on c = some k) : Tri s i (pay c s k x) := by
  unfold pay; dsimp only; repeat' split
  all_goals first | exact Tr.tri (W := []) (.of rfl rfl rfl ⟨rfl, rfl⟩) | exact (Tr.then (.of rfl rfl rfl ⟨rfl, rfl⟩) fun _ => poll_tr mem_cons_self).tri (W := [_]) (by simp [State.fix, on_some h])
theorem go_tri {k q i} (h : s.on c = some k) (w : Wd s i q.rid) : Tri s i (go c s k q) := by
  unfold go; extract_lets q' s0 t; refine Tr.cut (W := [q.rid]) (t := t) (by split; exact form_tr; exact poll_tr mem_cons_self) (.inl ⟨rfl, by simp [t, s0, State.fix, State.upd, on_some h]⟩) rfl fun x u => .inl ?_
  rwa [show x.1 = q.rid by simpa using u]
theorem elim' {α β} {p : β → Prop} {o : Option α} {a f} (x : p a) (y : ∀ z, o = some z → p (f z)) : p (o.elim a f) := by cases o; exact x; exact y _ rfl
theorem act_tri (i) : Tri s i (act c s i) := by
  have z {i o} (n : prs o = [] ∧ shs o = [] := by exact ⟨rfl, rfl⟩) : Tri s i (s, o) := Tr.tri (W := []) (.of rfl rfl rfl n)
  cases i <;> unfold act <;> dsimp only
  case user u =>
    unfold user; dsimp only; repeat' split
    all_goals first | exact z | exact side_tr.tri (W := []) | contradiction | (refine Tr.tri (W := []) (t := s) ?_; trv; done) | exact elim_ z fun _ => pay_tri ‹_› | skip
    · exact Tr.tri (W := []) (.of rfl rfl rfl ⟨rfl, rfl⟩) (by simp [State.fix])
    · exact ⟨fun _ => .nil, nofun, fun _ => .inl, fun _ => .inr, .inl rfl, .inl ⟨filter_sublist, rfl⟩⟩
    · cases s.file _ <;> exact Tr.tri (W := []) (.of rfl rfl rfl ⟨rfl, rfl⟩)
    · exact ((Tr.each fun q m => care_tr (mem_map_of_mem m)).then fun _ => .of rfl rfl rfl ⟨rfl, rfl⟩).tri (W := s.rids)
    · exact elim' (pay_tri ‹_›) fun q e => go_tri ‹_› (.inl ⟨_, q, mem_reverse.1 (mem_of_find?_eq_some e), rfl, rfl, by have := find?_some e; grind⟩)
    · generalize E.addr .. = o; cases o; exact z; rename_i a; simp only [Option.toList, flatMap_cons, flatMap_nil, append_nil]; generalize e : filter .. = l
      have p : prs (l.map fun d => Out.shw d.1 d.2 a.2) = [] := by simp [prs]
      refine ⟨fun _ => p ▸ .nil, p ▸ nofun, fun _ => .inl, fun _ => .inr, ?_, .inl ⟨.refl _, rfl⟩⟩
      have m (x) (u : x ∈ l) := (mem_filter.1 (e ▸ u)).2
      rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩; exact .inl rfl; exact .inr ⟨⟨_, rfl⟩, fun _ => by have := m x mem_cons_self; simp_all [shs]⟩
      exact .inr ⟨⟨_, rfl⟩, fun h => by have : Apart (x :: y :: l) := e ▸ h.filter _; have := (pairwise_cons.1 this).1 y mem_cons_self; have := m x mem_cons_self; have := m y (by simp); grind⟩
    all_goals exact elim' z fun q e => go_tri ‹_› (.inr (by rw [show q.rid = _ by simpa using find?_some e]; simp))
  case card m d =>
    have y {t : State E} {o} (a : t.tried = s.tried) (n : prs o = [] ∧ shs o = []) : Tri s (.card m d) (t, o) := (Tr.of (r := (t, o)) rfl rfl rfl n).cut (p := fun _ => true) (.inr ⟨⟨_, _, rfl⟩, rfl⟩) (a.trans flt) nofun
    split; exact z; split; (split; exact z; exact elim_ (y rfl ⟨rfl, rfl⟩) fun _ => by unfold keys; split <;> exact y rfl ⟨rfl, rfl⟩); split; exact z
    rename_i o _; cases o; exact y rfl ⟨rfl, rfl⟩; simp only [R.then, Option.elim, keys]; split <;> exact y rfl ⟨rfl, rfl⟩
  case part => repeat' split
               all_goals first | exact z | exact Tr.tri (W := []) (by trv) | exact Tr.tri (W := []) (.of rfl rfl rfl (by simp [prs, shs, toAll])) (by simp only [State.fix, En.offer]; split <;> rfl)
  case blocks => split; exact z; rename_i h; exact tend_tri (by cases e : s.core <;> simp_all) ⟨rfl, rfl, rfl⟩ (by split <;> exact ⟨rfl, rfl⟩)
  case feed => split; exact Tr.tri (W := []) (by trv); rename_i h; refine Tri.post ?_ fun _ => by trv
               exact tend_tri (o := []) (by cases e : s.core <;> simp_all) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
  case made => split; rotate_left; exact z; cases s.file _ <;> exact elim_ (Tr.tri (W := []) (.of rfl rfl rfl ⟨rfl, rfl⟩)) fun _ => Tr.tri (W := []) (.of rfl rfl rfl ⟨rfl, rfl⟩)
  case wake => exact Tr.tri (W := []) (.each fun _ _ => fire_tr _)
  case proved => split <;> exact Tr.tri (W := []) (by trv)
  case aux => split; exact z; exact side_tr.tri (W := [])
  case tip => split; exact z; exact z (by simp [prs, shs, bal, State.sync])
  case pressed =>
    split; rotate_left; exact z; split; exact z; split; exact Tr.tri (W := []) (Tr.then (.of rfl rfl rfl ⟨rfl, rfl⟩) fun _ => by split; exact form_tr; trv)
    repeat' split
    all_goals first | exact Tr.tri (W := []) (.of rfl rfl rfl ⟨rfl, rfl⟩) | exact (poll_tr mem_cons_self).tri (W := [_])
theorem step_tri (i) : Tri (wk c s) i (step c s i) := (act_tri i).post fun _ => by split <;> trv
structure Cd (s : State E) : Prop where
  one : E.n = 1 → (s.cards.map (E.cdAcct ·.2)).Nodup ∧ ∀ k ∈ s.sig.kv, ∃ l, E.keys1 l = some k.1 ∧ s.cards.map (·.2) ⊆ l ∧ (l.map E.cdAcct).Nodup
  many : E.n ≠ 1 → (s.cards.map (·.1)).Nodup ∧ ∀ x ∈ s.cards, toString x.1 ∈ s.en.seen
theorem Cd.apart (h : Cd s) : Apart s.cards := if n : E.n = 1 then (pairwise_map.1 (h.one n).1).imp .inr else (pairwise_map.1 (h.many n).1).imp .inl
theorem Cd.start {l f} : Cd (start (E := E) l f).1 := ⟨fun _ => ⟨.nil, nofun⟩, fun _ => ⟨.nil, nofun⟩⟩
theorem Cd.sub (h : Cd s) {t : State E} (a : t.cards.Sublist s.cards) (b : t.fix.2 = s.fix.2) (K : ∀ k ∈ s.sig.kv, ∃ k' ∈ t.sig.kv, k'.1 = k.1) : Cd t := by
  refine ⟨fun n => ⟨(h.one n).1.sublist (a.map _), fun k m => ?_⟩, fun n => ⟨(h.many n).1.sublist (a.map _), fun x m => (show t.en.seen = s.en.seen from congrArg (·.1) b).symm ▸ (h.many n).2 x (a.subset m)⟩⟩
  obtain ⟨k0, e⟩ := Option.isSome_iff_exists.1 ((congrArg (·.2) b).symm.trans (show t.core.isSome = true by obtain ⟨_, e, -⟩ := Option.map_eq_some_iff.1 m; simp [e]))
  have u := Option.mem_map_of_mem (fun k : St E.sys => (k.k, k.v, k.time, k.got)) e; obtain ⟨k', x, y⟩ := K _ u; cases x.symm.trans m
  exact y ▸ ((h.one n).2 _ u).imp fun _ => .imp_right (.imp_left ((a.map _).subset.trans))
theorem Cd.wk (h : Cd s) : Cd (wk c s) := by
  unfold LedgerRules.ConsentProgram.wk; split; rotate_left; exact ⟨h.1, h.2⟩
  refine h.sub (.refl _) (by simp [State.fix]) fun k m => ?_; obtain ⟨k, e, rfl⟩ := Option.map_eq_some_iff.1 m
  refine ⟨_, by simp only [State.sig, e, Option.map]; rfl, ?_⟩; dsimp only; split; exact (boot_eq ..).1; rfl
/-- Cd is kept by a step, given ky: every sig.kv entry of the worked state has an entry with the same key after the step -/
theorem Cd.step (h : Cd s) {i} (ky : ∀ k ∈ (LedgerRules.ConsentProgram.wk c s).sig.kv, ∃ k' ∈ (step c s i).1.sig.kv, k'.1 = k.1) : Cd (step c s i).1 := by
  have h := h.wk (c := c); rcases (step_tri (c := c) (s := s) i).cd with a | ⟨m, d, rfl⟩; exact h.sub a.1 a.2 ky
  clear ky
  suffices Cd (act c (LedgerRules.ConsentProgram.wk c s) (.card m d)).1 by show Cd ((act c (LedgerRules.ConsentProgram.wk c s) _).then _).1; unfold R.then; dsimp only; split <;> exact ⟨this.1, this.2⟩
  generalize LedgerRules.ConsentProgram.wk c s = s at h; unfold act; dsimp only; split; exact h; split
  · split; exact h; rename_i n z; simp only [not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at z
    have a : (((m, d) :: s.cards).map (E.cdAcct ·.2)).Nodup := nodup_cons.2 ⟨by simpa using z.2.2, (h.one n).1⟩
    refine elim' (p := fun r : R E => Cd r.1) ⟨fun _ => ⟨a, by simp [State.sig, z.1]⟩, (absurd n ·)⟩ fun k e => ?_
    unfold keys; rw [if_neg (by simp [z.1])]; refine ⟨fun _ => ⟨a, fun _ u => ?_⟩, (absurd n ·)⟩; cases u
    exact ⟨_, (Option.filter_eq_some_iff.1 e).1, fun _ => id, by rwa [map_map]⟩
  · split; exact h; rename_i n _ en o e; obtain ⟨_, -, -, x, -, y, -⟩ := En.card_file e
    have a (t : State E) (u : t.cards = (m, d) :: s.cards) (v : t.en = en) : Cd t := ⟨(absurd · n), fun _ => by
      rw [u, v, y]; exact ⟨nodup_cons.2 ⟨fun w => let ⟨b, p, q⟩ := mem_map.1 w; x (q ▸ (h.many n).2 b p :), (h.many n).1⟩, forall_mem_cons.2 ⟨mem_cons_self, fun b p => mem_cons_of_mem _ ((h.many n).2 b p)⟩⟩⟩
    cases o; exact a _ rfl rfl; simp only [R.then, Option.elim, keys]; split <;> exact a _ rfl rfl
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.Cd.step
