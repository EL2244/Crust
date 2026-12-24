import WalletProgram.AdapterStep
/-! ONCE: frames of the program that need no invariant. -/
namespace LedgerRules.HostCore
open List
variable {S : Sys}
theorem fold_nd {α β γ} {n : α → γ} {f : List α → β → List α} (h : ∀ m b, f m b = m ∨ ∃ e, f m b = m ++ [e] ∧ ∀ y ∈ m, n y ≠ n e) : ∀ (l : List β) {m}, (m.map n).Nodup → ((l.foldl f m).map n).Nodup
  | [], _, i => i
  | b :: l, m, i => fold_nd h l <| by
    rcases h m b with e | ⟨x, e, z⟩ <;> rw [e]; exact i
    rw [map_append]; exact nodup_append.2 ⟨i, by simp, fun _ u _ v => by obtain ⟨y, u', rfl⟩ := mem_map.1 u; cases mem_singleton.1 v; exact z y u'⟩
theorem pick_nd (v : View S) (pend a) : ((v.pick pend a).2.map (S.nid ·.x)).Nodup ∧ ∀ e ∈ (v.pick pend a).2, e ∈ v.held := by
  refine ⟨fold_nd (fun m b => ?_) _ (fold_nd (fun m q => ?_) _ .nil), fun e u => ?_⟩
  · split; exact .inr ⟨b, rfl, by simp_all⟩; exact .inl rfl
  · split; exact .inl rfl
    rename_i z; cases f : find? ..; exact .inl (by simp); have := find?_some f
    refine .inr ⟨_, rfl, fun y u e => z ?_⟩; simp only [meets, Bool.or_eq_true, any_eq_true, Bool.and_eq_true] at this ⊢; exact .inr ⟨y, u, by simpa [e] using this.1⟩
  · have := (mem_filter.1 (pick_sub v pend a e u)).1; split at this <;> exact (mem_filter.1 this).1
end LedgerRules.HostCore
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
variable {E : Env} {c : Ctx E} {s : State E}
def Z (s : State E) : Prop := s.sure = 0 ∨ s.sureOf = []
theorem Z.of {t : State E} (h : Z s) (e : t.misc = s.misc) : Z t := h.imp (congrArg (·.1) e).trans (congrArg (·.2.1) e).trans
theorem Z.wk (h : Z s) : Z (wk c s) := by unfold LedgerRules.ConsentProgram.wk; split; exact .inr rfl; exact h
theorem Z.step (h : Z s) {i} (n : ∀ j, i ≠ .user (.go .doubt j)) : Z (step c s i).1 := by
  obtain ⟨_, _, _, _, _, _, f, -, -, -, z⟩ := step_misc (c := c) (s := s) i; refine Z.of ?_ f.1
  rcases z with z | z | ⟨rfl, rfl | ⟨j, z, -⟩⟩; exact .inl z; exact .inr z; exact h.wk; exact absurd z (n j)
theorem Z.no (h : Z s) {k x} : (askOf c s k x).sure = false := by rcases h with h | h <;> simp [askOf, h, doubt]
def Out.low : Out E → Prop | .note _ | .ask .. | .save | .timer _ => True | _ => False
def Shp (o : List (Out E)) : Prop := ∃ x l co q, .planned x l co q ∈ o ∧ ∀ y ∈ o, y.low ∨ y = .planned x l co q ∨ ∃ m r z, y = .press m q.rid r z
theorem poll_out {q} : ∀ o ∈ (poll c s q).2, o.low ∨ ∃ m r z, o = .press m q.rid r z := by
  unfold poll; split; simp; dsimp only; generalize take .. = l; split; simp [Out.low]; intro o u; obtain ⟨_, -, rfl⟩ := mem_map.1 u; exact .inr ⟨_, _, _, rfl⟩
theorem pay_out {k x} : Z (pay c s k x).1 ∧ ((∀ o ∈ (pay c s k x).2, o.low) ∨ Shp (pay c s k x).2) := by
  unfold pay; dsimp only; repeat' split
  all_goals first | exact ⟨.inl rfl, .inl (one trivial)⟩ | skip
  refine ⟨.inr ((congrArg (·.2.1) (poll_fr (c := c)).1).trans rfl), .inr ⟨_, _, _, _, mem_append_left _ (.tail _ (.head _)), fun y u => (mem_append.1 u).elim (fun u => ?_) fun u => (poll_out y u).imp_right .inr⟩⟩
  simp only [mem_cons, not_mem_nil, or_false] at u; rcases u with rfl | rfl; exact .inl trivial; exact .inr (.inl rfl)
theorem go_npO {k q x l co y} : .planned x l co y ∉ (go c s k q).2 := by
  unfold go; dsimp only; split; rotate_left; exact fun u => by simpa [Out.low] using poll_out _ u
  unfold form arm; dsimp only; repeat' split
  all_goals simp
theorem elim2 {α β} {p : β → Prop} {o : Option α} {a f} (x : p a) (y : ∀ z, o = some z → p (f z)) : p (o.elim a f) := by cases o; exact x; exact y _ rfl
def WO (s : State E) (u : User E) (o : List (Out E)) : Prop := ((∀ y ∈ o, y.low) ∨ Shp o) ∨ (∀ x l co y, .planned x l co y ∉ o) ∧ ∃ x, ∃ q ∈ s.pend, u = .pay x ∧ q.aid = E.aid x
theorem word_outO {u} (h : (∃ x, u = .pay x) ∨ ∃ j, u = .go .redo j) : WO s u (user c s u).2 := by
  rcases h with ⟨x, rfl⟩ | ⟨j, rfl⟩ <;> unfold user <;> dsimp only <;> repeat' split
  all_goals first | exact .inl (.inl (one trivial)) | contradiction | skip
  · exact elim2 (p := fun r : R E => WO s (.pay x) r.2) (.inl pay_out.2) fun q f => .inr ⟨fun _ _ _ _ => go_npO, _, q, mem_reverse.1 (mem_of_find?_eq_some f), rfl, by have := find?_some f; simp_all⟩
  · exact elim_ (p := fun r : R E => WO s (.go .redo j) r.2) (.inl (.inl fun _ m => absurd m not_mem_nil)) fun _ => .inl pay_out.2
theorem step_beat {i} : ∃ b o, step c s i = ({ (act c (wk c s) i).1 with beat := b }, (act c (wk c s) i).2 ++ o) ∧ ∀ y ∈ o, y.low := by
  show ∃ b o, (act c (wk c s) i).then _ = _ ∧ _; unfold R.then; dsimp only; split; exact ⟨_, _, rfl, nofun⟩; exact ⟨_, _, rfl, one trivial⟩
theorem sure_pay (h : Z s) {j x c'} (e : c'.now = c.now) (n : ∀ q ∈ s.pend, q.aid ≠ E.aid x) : Z (step c' (step c s (.user (.go .doubt j))).1 (.user (.pay x))).1 := by
  have sn := step_seen (c := c) (s := s) (i := .user (.go .doubt j)); have hz := h.wk (c := c)
  have n : ∀ q ∈ (wk c s).pend, q.aid ≠ E.aid x := fun q u => by obtain ⟨y, v, z⟩ := mem_map.1 ((wk_pl (c := c)).1 ▸ mem_map_of_mem u : q.id ∈ s.sig.pl); exact fun t => n y v ((congrArg (·.2.1) z :).trans t)
  have : Z (step c s (.user (.go .doubt j))).1 ∨ (step c s (.user (.go .doubt j))).1.pend = (wk c s).pend ∧ ∃ k, (step c s (.user (.go .doubt j))).1.on c = some k := by
    obtain ⟨_, _, z, -⟩ := step_beat (c := c) (s := s) (i := .user (.go .doubt j)); rw [z]; unfold act user; dsimp only; repeat' split
    all_goals first | exact .inl hz | contradiction | exact .inr ⟨rfl, _, ‹_›⟩
  generalize (step c s _).1 = t at sn this; obtain z | ⟨p, k, o⟩ := this; exact z.step nofun
  obtain ⟨_, _, z, -⟩ := step_beat (c := c') (s := t) (i := .user (.pay x)); rw [z]
  have w : wk c' t = t := by unfold wk; rw [if_neg (by unfold slept; omega), e, ← sn]
  have o : t.on c' = some k := by rw [← o]; simp only [State.on, clk, e]
  rw [w]; unfold act user; simp only [o]; rw [find?_eq_none.2 fun q u => by simp [n q (p ▸ mem_reverse.1 u)]]; exact pay_out.1
variable {N : HushGames.Net} {L : Link N E} {g : HushGames.Cfg N} {h : Host L g} {now co} {a : L.Eg → E.A}
theorem Z.run (z : Z h.s) {i} (n : ∀ j, i ≠ .user (.go .doubt j) := by exact nofun) : Z (h.run now co a i).s := (z.step n).of run_misc.1
attribute [local irreducible] Host.run Host.lane LedgerRules.ConsentProgram.step in
theorem Z.host (z : Z h.s) (ai : ∀ {k i x ln lg v y}, L.act k i x ln lg v = some y → E.aid y = L.aid i) (x) : Z (h.step now co x).s := by
  have lane (m) : Z (h.lane now co m).s := by unfold Host.lane; exact fold_ind (Q := fun b : Host L g => Z b.s) (fun _ _ _ q => q.run) z
  unfold Host.step; dsimp only; split
  · split; rotate_left; exact z
    rename_i y e; obtain ⟨k, -, e⟩ := Option.bind_eq_some_iff.1 e; generalize hb : foldl .. = b
    have q : Z b.s := hb ▸ fold_ind (Q := fun b : Host L g => Z b.s) (fun _ _ _ q => q.run) z
    generalize hb' : b.run .. = b'
    have q' : Z b'.s := hb' ▸ q.run (by cases find? _ b.s.pend <;> exact nofun)
    split; rotate_left; exact q'
    rename_i t; simp only [Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at t; refine Z.of ?_ run_misc.1
    have {j} : (b'.run now co (L.ora · [] [] []) (.user (.go .doubt j))).s = (LedgerRules.ConsentProgram.step (cx b' now co (L.ora · [] [] [])) b'.s (.user (.go .doubt j))).1 := by
      unfold Host.run; refine fold_ind (Q := fun b : Host L g => b.s = _) (fun b o m q => ?_) rfl
      rcases step_out m with m | ⟨_, rfl⟩; rotate_left; exact q
      rcases dull (.inr (.inr ⟨_, rfl⟩)) o m with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> exact q
    rw [this]; exact sure_pay (E := L.env g) q' rfl fun q u v => t.1.2 q u (v.trans (ai e))
  · cases Option.bind ..; exact z; exact Z.run (by exact z)
  case h_4 => exact fold_ind (Q := fun b : Host L g => Z b.s) (fun _ _ _ q => q.run) z
  case h_6 => cases h.s.core; exact z; exact z.run
  all_goals first | exact z.run | exact z | exact lane _ | exact (lane _).run
end LedgerRules.ConsentProgram
