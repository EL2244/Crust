import WalletProgram.PoolPayLiveness
/-! The cut on moves under which LIVE is proved, and what it keeps. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w v : World P} {i : Nat} {co : N.I}
def Act.short {I} : Act I → Bool | .pay _ a b _ => !a && !b | _ => true
/-- advice kept or lost, from the line's own disk or keyed files; acts are said once; payments are from the pool, with the default life -/
def liveCut (w : World P) : Move P → Bool
  | .boot _ own grp born _ src adv .. => adv.join.isNone && (src.getLeft?.bind (w.snaps[·]?)).all fun s => s.own == own && s.grp == grp && s.born == born
  | .act _ a .. => a.getLeft?.any (·.short) | .new a => a.short | _ => true
variable {A : Prop} {T : Nat → Act N.I → Prop}
variable (A T w) in
structure Iv : Prop where (hs : A → ∀ h ∈ w.hosts ++ w.snaps, h.ln.edit = false) (ac : ∀ i, ∀ a ∈ w.acts[i]?, T i a)
theorem Iv.of (I : Iv w A T) (v : World P) (a : v.hosts.map (·.ln.edit) = w.hosts.map (·.ln.edit) := by rfl) (b : v.snaps = w.snaps := by rfl) (c : v.acts = w.acts ∨ ∃ x, v.acts = w.acts ++ [x] ∧ T w.acts.length x := by exact .inl rfl) : Iv v A T :=
  ⟨fun t h m => (mem_append.1 m).elim (fun m => by obtain ⟨g, x, y⟩ := mem_map.1 (a ▸ mem_map_of_mem (f := fun x : Host P => x.ln.edit) m); exact y.symm.trans <| I.hs t g (mem_append_left _ x)) fun m => I.hs t h (mem_append_right _ (b ▸ m)),
    c.elim (· ▸ I.ac) fun ⟨x, e, s⟩ i y m => by
      rw [e, Option.mem_def, getElem?_append] at m; split at m; exact I.ac i y m
      have := (List.getElem?_eq_some_iff.1 m).1; simp at this; cases show i = w.acts.length by omega
      simp at m; exact m ▸ s⟩
theorem Iv.new (I : Iv w A T) {g} (o : ∀ j, j ≠ i → v.hosts[j]? = w.hosts[j]?) (n : v.hosts[i]? = some g) (s : ∀ x ∈ v.snaps, x ∈ w.snaps ∨ x = g) (a : v.acts = w.acts) (q : A → g.ln.edit = false) : Iv v A T :=
  ⟨fun t h m => (mem_append.1 m).elim (fun m => by
      obtain ⟨j, m⟩ := mem_iff_getElem?.1 m; by_cases e : j = i; subst e; cases n.symm.trans m; exact q t; exact I.hs t h (mem_append_left _ (mem_of_getElem? (o j e ▸ m))))
    fun m => (s h m).elim (fun m => I.hs t h (mem_append_right _ m)) (· ▸ q t), a ▸ I.ac⟩
theorem Iv.feed (I : Iv w A T) {x} : Iv (feed E i co w x) A T := by
  cases a : w.hosts[i]? with
  | none => rwa [show HushGames.feed E i co w x = w by unfold HushGames.feed; rw [a]]
  | some h => obtain ⟨g, d⟩ := feed_fed (E := E) (co := co) (x := x) a
              exact I.new d.oth d.new (by simp [d.snaps]) (feed_fm (E := E) i co w x).same.2.2.2 fun t => d.ln.1.trans (I.hs t h (mem_append_left _ (mem_of_getElem? a)))
theorem Iv.at (I : Iv w A T) {f} (e : ∀ h, (f h).ln.edit = h.ln.edit := by exact fun _ => rfl) : Iv (w.at i f) A T := I.of _ (map_modify' e ..)
theorem Iv.answer (I : Iv w A T) {k no} : Iv (answer E w k co no) A T := by
  refine I.of _ ?_ answer_eq.1.2.2.2.1 (.inl (by simp only [answer_eq.1])); rcases answer_inv (E := E) (w := w) (k := k) (co := co) (no := no) with e | ⟨_, _, -, -, -, -, -, -, e⟩ <;> rw [e]
  conv => rhs; rw [← zipIdx_map_fst 0 w.hosts]
  rw [map_map, map_map]; exact map_congr_left fun _ _ => by simp only [Function.comp]; split <;> rfl
theorem iv_fold {α} {f : World P → α → World P} (h : ∀ w a, Iv w A T → Iv (f w a) A T) : ∀ (l : List α) {w}, Iv w A T → Iv (l.foldl f w) A T | [], _, I => I | a :: l, _, I => iv_fold h l (h _ a I)
theorem Iv.pass (I : Iv w A T) {h slow} : Iv (pass E w i h slow co) A T := by
  have b : Iv (pBeg i h w) A T := by unfold pBeg; split; exact I.at; exact I.at.at
  have o (v : World P) (J : Iv v A T) : Iv (pOld E i co v) A T := by unfold pOld; split; exact J; exact J.feed
  have n (v : World P) (y) (J : Iv v A T) : Iv (pNet E i co v y) A T := by unfold pNet; split; exact J.feed; exact J
  rw [pass_eq]; refine Iv.at (o _ (iv_fold (fun v x J => ?_) _ (iv_fold (fun v x => n v _) _ (n _ _ b))).feed).feed.feed fun _ => by split <;> rfl
  unfold pRep; split; exact J; split; exact J.at; exact (J.answer.of _).feed
theorem Iv.move (I : Iv w A T) {m} (c : A → liveCut w m = true) (d : ∀ x, (m = .new x ∨ ∃ i s c, m = .act i (.inl x) s c) → T w.acts.length x) (h : move E w m = some v) : Iv v A T := by
  cases m <;> simp only [HushGames.move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some, grd, Bool.and_eq_true, liveCut] at h c
  case boot j _ grp _ _ src _ _ _ co =>
    obtain ⟨_, t, rfl⟩ := h; have l := of_decide_eq_true t.1.1; generalize hg : Host.mk .. = g; have p := (put_at (E := E) (h := g) l).1; generalize P.tip _ = o; generalize some (Tok.boot ..) = k; generalize Prod.snd (P.boot ..) = os
    obtain ⟨y, d⟩ := close_cl (E := E) (co := co) (h := g) (old := o) (tok := k) (os := os) (List.getElem?_eq_some_iff.1 p).1; have q := d.lv; simp only [Host.lv, Prod.mk.injEq] at q
    refine I.new (fun n e => (d.oth n e).trans (put_inv l e)) d.new (fun x u => by rw [d.snaps] at u; simpa [put] using u) (close_fm (h := g) p rfl).same.2.2.2 fun a => ?_
    rw [show y.ln.edit = g.ln.edit from q.2.2.2.2.1.1, ← hg]; have c1 := (c a).1; have c2 := (c a).2; clear c d q p hg t; cases e : src.getLeft?.bind (w.snaps[·]?); simp_all
    obtain ⟨_, -, u⟩ := Option.bind_eq_some_iff.1 e; have := I.hs a _ (mem_append_right _ (mem_of_getElem? u)); simp_all [Option.filter_some]
  case image => obtain ⟨s, x, rfl⟩ := h; obtain ⟨x, l⟩ := Option.filter_eq_some_iff.1 x; have l := of_decide_eq_true l
                exact I.new (fun _ e => put_inv l e) (put_at (E := E) l).1 (fun _ => .inl) rfl (I.hs · s (mem_append_right _ (mem_of_getElem? x)))
  case mine =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h; refine I.of _ ?_ mine_e.1.2.2.2.1 (.inl (by simp only [mine, ring_def]))
    rw [mine_hosts, map_map]; exact map_congr_left fun _ _ => by simp only [Function.comp, mineH]; repeat' split
                                                                 all_goals rfl
  case act a _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; refine Iv.feed ?_; split; exact I
    cases a; exact I.of _ (c := .inr ⟨_, rfl, d _ (.inr ⟨_, _, _, rfl⟩)⟩); exact I.of _ (c := .inl (append_nil _))
  case press => subst h; exact I.answer
  case reply => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; exact I.feed
  case forge => obtain ⟨_, _, _, _, rfl⟩ := h; exact I.feed
  case pass => obtain ⟨_, _, rfl⟩ := h; exact I.pass
  case drop => obtain ⟨_, _, rfl⟩ := h; exact (I.of _ (by rw [map_map]; rfl)).feed
  case mean => obtain ⟨_, _, rfl⟩ := h; exact I.of _
  case net => obtain ⟨_, rfl⟩ := h; exact I.feed
  case lose => obtain ⟨_, rfl⟩ := h; exact I.of _ (by rw [map_map]; exact map_congr_left fun _ _ => by simp only [Function.comp]; split <;> rfl)
  case new => obtain ⟨_, rfl⟩ := h; exact I.of _ (c := .inr ⟨_, rfl, d _ (.inl rfl)⟩)
  case wait => subst h; exact I.of _
  case lie => subst h; exact I.of _
  all_goals subst h; exact I.feed
theorem PlayOn.iv {C} (c : ∀ w m, C w m → (A → liveCut w m = true) ∧ ∀ x, (m = .new x ∨ ∃ i s c, m = .act i (.inl x) s c) → T w.acts.length x) (p : PlayOn U E C w) : Iv w A T := by
  induction p with
  | nil => exact ⟨fun _ => nofun, nofun⟩
  | cons p x t h I => obtain ⟨_, _, a, rfl, -⟩ := step_mid p.play t h; exact (I.move (c _ _ x).1 (c _ _ x).2 a).of _
theorem PlayOn.mono {C D : World P → Move P → Prop} (c : ∀ w m, C w m → D w m) (p : PlayOn U E C w) : PlayOn U E D w := by induction p with | nil => exact .nil | cons _ x t h i => exact i.cons (c _ _ x) t h
theorem Leads.le {F} (k : Leads v F) (l : Le w v) : Leads w F := fun a c r y => let ⟨t, s⟩ := l.chains; k a c (r ++ t) (s.symm.trans (by simp [y]))
/-- a run whose moves pass C -/
def Along (E : Env N) (C : World P → Move P → Prop) (ms : List (Move P)) : Prop := ∀ a m w, a ++ [m] <+: ms → run E a = some w → C w m
theorem playOn_of {C ms} (c : Along E C ms) : ∀ (a : List (Move P)) {w}, a.reverse <+: ms → run E a.reverse = some w → PlayOn (.of E ms) E C w
  | [], _, _, h => by cases h; exact .nil
  | m :: a, v, p, h => by
    have h0 := h; rw [reverse_cons] at p h h0; simp only [run, foldlM_append, Option.bind_eq_bind, Option.bind_eq_some_iff, foldlM_cons, foldlM_nil, Option.pure_def, Option.some.injEq, exists_eq_right] at h
    obtain ⟨w, x, y⟩ := h; have q := (prefix_append _ _).trans p; have u : m ∈ ms := p.subset (by simp)
    exact .cons (playOn_of c a q x) (c _ _ _ p x) y ⟨.inr ⟨m, u, rfl⟩, .inl rfl, fun _ _ _ e c z => ⟨w, _, ⟨_, q, x⟩, e ▸ u, z⟩, fun r z _ o => ⟨v, ⟨_, p, h0⟩, r, z, o, rfl⟩, fun _ _ z => ⟨v, ⟨_, p, h0⟩, z⟩,
      fun s z => ⟨⟨v, ⟨_, p, h0⟩, s, z, rfl⟩, fun _ _ _ _ _ _ o => ⟨v, ⟨_, p, h0⟩, s, z, _, _, _, _, _, o⟩⟩⟩
end LedgerRules.HushGames
