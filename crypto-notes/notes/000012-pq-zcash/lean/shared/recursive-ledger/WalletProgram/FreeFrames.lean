import WalletProgram.OutputMeaning
/-! Frames that need no invariant. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
variable {E : Env} {c : Ctx E} {s : State E}
def State.misc (s : State E) := (s.sure, s.sureOf, s.seen, s.ok, s.found, s.cards, s.synced)
def Asks (s : State E) (r : R E) : Prop := ∀ x ∈ r.1.asked, x ∈ s.asked ∨ ∃ y l, .press x.2 x.1 y l ∈ r.2
def Frm (s : State E) (r : R E) : Prop := r.1.misc = s.misc ∧ Asks s r ∧ (r.1.core = none → s.pend = [] → r.1.pend = [] ∧ r.1.load = s.load) ∧ (s.core.isSome → r.1.core.isSome)
theorem Frm.then {r f} (a : Frm s r) (b : ∀ s, Frm s (f s)) : Frm s (r.then f) := have b := b r.1
  ⟨b.1.trans a.1, fun x u => (b.2.1 x u).elim (fun u => (a.2.1 x u).imp_right fun ⟨y, l, m⟩ => ⟨y, l, mem_append_left _ m⟩) fun ⟨y, l, m⟩ => .inr ⟨y, l, mem_append_right _ m⟩,
    fun n p => have n' : r.1.core = none := by cases e : r.1.core; rfl; have := b.2.2.2 (by simp [e]); simp [show (f r.1).1.core = none from n] at this
      have x := a.2.2.1 n' p; have y := b.2.2.1 n x.1; ⟨y.1, y.2.trans x.2⟩, fun n => b.2.2.2 (a.2.2.2 n)⟩
theorem Frm.each {α} {f : α → State E → R E} {l} (h : ∀ a s, Frm s (f a s)) : Frm s (each l s f) := by
  unfold LedgerRules.ConsentProgram.each; have : Frm s (s, []) := ⟨rfl, fun _ => .inl, fun _ p => ⟨p, rfl⟩, id⟩; generalize ((s, []) : R E) = r at this
  induction l generalizing r with | nil => exact this | cons a l ih => exact ih _ (this.then (h a))
theorem Frm.pre {t r} (a : Frm t r) (b : Frm s (t, [])) : Frm s r :=
  ⟨a.1.trans b.1, fun x u => (a.2.1 x u).elim (fun u => .inl ((b.2.1 x u).resolve_right (by simp))) .inr,
    fun n p => have n' : t.core = none := by cases e : t.core; rfl; have := a.2.2.2 (by simp [e]); simp [n] at this
      have x := b.2.2.1 n' p; have y := a.2.2.1 n x.1; ⟨y.1, y.2.trans x.2⟩, fun n => a.2.2.2 (b.2.2.2 n)⟩
macro "frm" : tactic => `(tactic| (refine ⟨rfl, fun _ u => .inl ?_, fun n p => ?_, ?_⟩; (first | exact u | exact (mem_filter.1 u).1 | exact (mem_filter.1 (mem_filter.1 u).1).1); (first | exact ⟨p, rfl⟩ | exact ⟨congrArg (map _) p, rfl⟩ | exact nomatch n); (first | exact id | exact fun _ => rfl | exact (Option.isSome_map ..).trans)))
theorem form_fr {q f n} : Frm s (form c s q f n) := by unfold form; dsimp only; repeat' split
                                                       all_goals frm
theorem poll_fr {q} : Frm s (poll c s q) := by
  unfold poll; split; frm; dsimp only; generalize take .. = l
  refine ⟨rfl, fun x u => (mem_append.1 u).symm.imp_right fun u => ?_, fun _ p => by simp_all [State.upd], id⟩
  obtain ⟨y, v, rfl⟩ := mem_map.1 u; obtain ⟨n, w⟩ := mem_iff_getElem?.1 v; dsimp only; rw [if_neg (by cases l; cases v; simp)]
  exact ⟨_, _, mem_map.2 ⟨(y, n), mem_zipIdx_iff_getElem?.2 w, rfl⟩⟩
theorem care_fr q s : Frm s (care c q s) := by
  unfold care; dsimp only; split; frm; generalize (@ite _ _ (_) Try.resend _) = tt; repeat' split
  all_goals first | exact form_fr | exact poll_fr | exact Frm.then (by frm) fun _ => form_fr | frm
theorem fire_fr h s : Frm s (fire c h s) := by
  unfold fire; dsimp only; repeat' split
  all_goals first | exact form_fr.pre (by frm) | frm
theorem side_fr {m} : Frm s (side c s m) := by unfold side; split <;> frm
theorem bal_fr : Frm s (bal c s) := ⟨rfl, fun _ => .inl, fun _ p => ⟨p, rfl⟩, id⟩
theorem tend_fr {k} : Frm s (tend c s k) := (((side_fr.then fun _ => .each fire_fr).then fun _ => .each care_fr).then fun _ => bal_fr).pre (by frm)
theorem keys_fr {k} : Frm s (keys s k) := by unfold keys; split <;> frm
theorem go_fr {k q} : Frm s (go c s k q) := by unfold go; dsimp only; split; exact form_fr.pre (by frm); exact poll_fr.pre (by frm)
/-- what an input does to the user's waivers -/
def Misc (c : Ctx E) (s : State E) (i : In E) (r : R E) : Prop := ∃ a b o f y z, Frm { s with sure := a, sureOf := b, ok := o, found := f, synced := y, cards := z } r ∧
  ((∀ f h b, i = .feed f h b false → y = false) ∧ (y = s.synced ∨ i.chain = true ∨ i = .user .rescan) ∧ (s.cards ⊆ z ∨ ∃ m, i = .user (.lost m))) ∧ (o = s.ok ∨ o = c.now / 1000 ∧ ∃ j, i = .user (.go .oldTip j)) ∧
  (f = s.found ∨ E.n ≠ 1) ∧ (a = 0 ∨ b = [] ∨ b = s.sureOf ∧ (a = s.sure ∨ ∃ j, i = .user (.go .doubt j) ∧ b.head? = some j))
theorem Frm.misc {i r} (h : Frm s r) (n : ∀ f h b, i = .feed f h b false → s.synced = false := by exact nofun) : Misc c s i r := ⟨_, _, _, _, _, _, h, ⟨n, .inl rfl, .inl fun _ => id⟩, .inl rfl, .inl rfl, .inr (.inr ⟨rfl, .inl rfl⟩)⟩
theorem pay_misc {u k x} : Misc c s (.user u) (pay c s k x) ∧ ∀ y l co q, .planned y l co q ∈ (pay c s k x).2 → (pay c s k x).1.sureOf = [] := by
  unfold pay; dsimp only; repeat' split
  all_goals first | exact ⟨Frm.misc (by frm), by simp⟩ | exact ⟨⟨0, _, _, _, _, _, by frm, ⟨nofun, .inl rfl, .inl fun _ => id⟩, .inl rfl, .inl rfl, .inl rfl⟩, by simp⟩ | skip
  exact ⟨⟨_, [], _, _, _, _, Frm.then (by frm) fun _ => poll_fr, ⟨nofun, .inl rfl, .inl fun _ => id⟩, .inl rfl, .inl rfl, .inr (.inl rfl)⟩, fun _ _ _ _ _ => (congrArg (·.2.1) (poll_fr (c := c)).1).trans rfl⟩
theorem elim_ {α β} {p : β → Prop} {o : Option α} {a f} (x : p a) (y : ∀ z, p (f z)) : p (o.elim a f) := by cases o; exact x; exact y _
theorem act_misc (i) : Misc c s i (act c s i) := by
  cases i <;> unfold act <;> dsimp only
  case user u =>
    unfold user; dsimp only; repeat' split
    all_goals first | (refine Frm.misc ?_; frm) | exact Frm.misc side_fr | exact Frm.misc bal_fr | exact elim_ pay_misc.1 (fun _ => Frm.misc go_fr) | exact elim_ (Frm.misc (by frm)) (fun _ => Frm.misc go_fr) | exact elim_ (Frm.misc (by frm)) (fun _ => pay_misc.1) | skip
    · exact ⟨_, _, _, true, _, _, by frm, ⟨nofun, .inl rfl, .inl fun _ => id⟩, .inl rfl, .inr ‹_›, .inr (.inr ⟨rfl, .inl rfl⟩)⟩
    · exact ⟨_, _, _, _, false, _, by frm, ⟨nofun, .inr (.inr rfl), .inl fun _ => id⟩, .inl rfl, .inl rfl, .inr (.inr ⟨rfl, .inl rfl⟩)⟩
    · exact ⟨_, _, _, _, _, _, by frm, ⟨nofun, .inl rfl, .inr ⟨_, rfl⟩⟩, .inl rfl, .inl rfl, .inr (.inr ⟨rfl, .inl rfl⟩)⟩
    · cases s.file _ <;> exact Frm.misc (by frm)
    · exact ⟨_, _, _, _, _, _, (Frm.each care_fr).then fun _ => bal_fr, ⟨nofun, .inl rfl, .inl fun _ => id⟩, .inr ⟨rfl, _, rfl⟩, .inl rfl, .inr (.inr ⟨rfl, .inl rfl⟩)⟩
    · contradiction
    · exact ⟨c.now, _, _, _, _, _, by frm, ⟨nofun, .inl rfl, .inl fun _ => id⟩, .inl rfl, .inl rfl, .inr (.inr ⟨rfl, .inr ⟨_, rfl, ‹_›⟩⟩)⟩
  case made => split; rotate_left; exact Frm.misc (by frm); cases s.file _ <;> exact elim_ (Frm.misc (by frm)) fun _ => Frm.misc (by frm)
  case wake => exact Frm.misc (Frm.each fire_fr)
  case feed =>
    split; exact ⟨_, _, _, _, false, _, by frm, ⟨fun _ _ _ _ => rfl, .inr (.inl rfl), .inl fun _ => id⟩, .inl rfl, .inl rfl, .inr (.inr ⟨rfl, .inl rfl⟩)⟩
    exact ⟨_, _, _, _, _, _, Frm.then (tend_fr.pre (by frm)) fun _ => by frm, ⟨fun _ _ _ e => by cases e; rfl, .inr (.inl rfl), .inl fun _ => id⟩, .inl rfl, .inl rfl, .inr (.inr ⟨rfl, .inl rfl⟩)⟩
  case card m d =>
    have z {r} (h : Frm { s with cards := (m, d) :: s.cards } r) : Misc c s (.card m d) r := ⟨_, _, _, _, _, _, h, ⟨nofun, .inl rfl, .inl (subset_cons_self ..)⟩, .inl rfl, .inl rfl, .inr (.inr ⟨rfl, .inl rfl⟩)⟩
    split; exact Frm.misc (by frm); split; (split; exact Frm.misc (by frm); exact z (elim_ (by frm) fun _ => keys_fr)); split; exact Frm.misc (by frm); exact z (Frm.then (by frm) fun _ => elim_ (by frm) fun _ => keys_fr)
  all_goals refine Frm.misc ?_
  case part | proved => repeat' split
                        all_goals frm
  case aux => split; frm; exact side_fr
  case tip => split; frm; exact bal_fr.then fun _ => by frm
  case blocks => split; frm; exact Frm.then (by frm) fun _ => tend_fr
  case pressed => split; rotate_left; frm; split; frm; split; exact Frm.then (by frm) fun _ => (by split; exact form_fr; frm); split; frm; split; frm; split; frm; exact poll_fr.pre (by frm)
theorem step_misc (i) : Misc c (wk c s) i (step c s i) := let ⟨a, b, o, f, y, z, h, r⟩ := act_misc (c := c) (s := wk c s) i; ⟨a, b, o, f, y, z, h.then fun _ => by split <;> frm, r⟩
theorem step_out {i o} (h : o ∈ (step c s i).2) : o ∈ (act c (wk c s) i).2 ∨ ∃ t, o = .timer t :=
  (mem_append.1 h).imp_right fun h => by generalize act .. = r at h; dsimp only at h; split at h; cases h; exact ⟨_, mem_singleton.1 h⟩
def Out.nb : Out E → Prop | .bal .. => False | _ => True
theorem form_nb {q f n} : ∀ o ∈ (form c s q f n).2, o.nb := by unfold form arm; dsimp only; repeat' split
                                                               all_goals simp [Out.nb]
theorem poll_nb {q} : ∀ o ∈ (poll c s q).2, o.nb := by
  unfold poll; split; simp; dsimp only; generalize take .. = l; split; simp [Out.nb]; intro o u; obtain ⟨_, -, rfl⟩ := mem_map.1 u; trivial
theorem pay_nb {k x} : ∀ o ∈ (pay c s k x).2, o.nb := by
  unfold pay; dsimp only; repeat' split
  all_goals first | exact one trivial | exact fun o u => (mem_append.1 u).elim (by simp only [mem_cons, not_mem_nil, or_false]; rintro (rfl | rfl) <;> trivial) (poll_nb o)
/-- pay and a redo show no balance; lost, drop and the answer to a doubt give only notes and asks -/
theorem word_nb {u} (h : (∃ x, u = .pay x) ∨ ∃ j, u = .go .redo j) : ∀ o ∈ (user c s u).2, o.nb := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> unfold user <;> dsimp only <;> repeat' split
  all_goals first | exact one trivial | contradiction | exact elim_ (p := fun r : R E => ∀ o ∈ r.2, o.nb) pay_nb (fun _ => by unfold go; dsimp only; split; exact form_nb; exact poll_nb) | exact elim_ (p := fun r : R E => ∀ o ∈ r.2, o.nb) nofun fun _ => pay_nb
theorem dull {u} (h : (∃ x, u = .lost x) ∨ (∃ x, u = .drop x) ∨ ∃ j, u = .go .doubt j) : ∀ o ∈ (user c s u).2, (∃ a, o = .note a) ∨ ∃ a b, o = .ask a b := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> unfold user <;> dsimp only <;> repeat' split
  all_goals first | contradiction | simp
theorem plan_sure {u y l co q} (h : (∃ x, u = .pay x) ∨ ∃ j, u = .go .redo j) (n : ∀ k q', Out.planned y l co q ∉ (go c s k q').2) : .planned y l co q ∈ (user c s u).2 → (user c s u).1.sureOf = [] := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> unfold user <;> dsimp only <;> repeat' split
  all_goals first | contradiction | exact elim_ (p := fun r : R E => _ ∈ r.2 → r.1.sureOf = []) ((pay_misc (u := .look)).2 _ _ _ _) (fun _ m => absurd m (n _ _)) | exact elim_ (p := fun r : R E => _ ∈ r.2 → r.1.sureOf = []) nofun (fun _ => (pay_misc (u := .look)).2 _ _ _ _) | simp
end LedgerRules.ConsentProgram
