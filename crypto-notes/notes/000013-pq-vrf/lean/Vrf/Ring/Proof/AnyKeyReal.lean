import Vrf.Ring.Proof.AnyKeyGames
/-! # What holds at the end of each run of the owner's game -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
variable {W : Ideal.World} {K X M V Y B α β σ Q : Type} {R : Q → Type}

/-- Facts on each pass of a loop that later calls keep hold at its end. -/
theorem mem_forEach {h : (x : Q) → σ → PMF (R x × σ)} {f : α → Prog Q R β} {P : α → β → σ → Prop}
    (keep : ∀ a b x s, P a b s → ∀ r ∈ (h x s).support, P a b r.2)
    (pass : ∀ a s, ∀ r ∈ (lawWith h (f a) s).support, P a r.1 r.2) (l : List α) (s : σ) :
    ∀ r ∈ (lawWith h (forEach l f) s).support, List.Forall₂ (P · · r.2) l r.1 := by
  induction l generalizing s with
  | nil => intro r hr; cases mem_lawWith_pure.1 hr; exact .nil
  | cons a l ih =>
    intro r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    cases mem_lawWith_pure.1 hr
    exact .cons (lawWith_inv (keep a x.1) _ (pass a s x hx) y hy) (ih _ y hy)
theorem forall₂_left {P : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ P l l') : ∀ a ∈ l, ∃ b ∈ l', P a b := by
  induction h with
  | nil => simp
  | cons h _ ih => simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨⟨_, .inl rfl, h⟩, fun a ha => (ih a ha).imp fun _ i => ⟨.inr i.1, i.2⟩⟩
theorem forall₂_right {P : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ P l l') : ∀ b ∈ l', ∃ a ∈ l, P a b :=
  forall₂_left h.flip

section Present
variable {A : Type} {F : Fn W K A V} (L : Labeller F) (ω : W.Ω)
theorem present_keeps (p q : A × V) (s : Seen W K A V) (h : (s.2 q).isSome) : (L.present ω p s).2 q = s.2 q := by
  unfold Labeller.present; split
  · rfl
  · exact update_of_ne (by rintro rfl; contradiction) ..
theorem present_ne {p q : A × V} (s : Seen W K A V) (h : q ≠ p) : (L.present ω p s).2 q = s.2 q := by
  unfold Labeller.present; split
  · rfl
  · exact update_of_ne h ..
theorem present_self (p : A × V) (s : Seen W K A V) : ((L.present ω p s).2 p).isSome := by
  unfold Labeller.present; split
  · assumption
  · simp
theorem present_some (p q : A × V) (s : Seen W K A V) (h : (s.2 q).isSome) : ((L.present ω p s).2 q).isSome := by
  rwa [present_keeps L ω p q s h]
/-- Each label fits its pair. -/
def Fit (F : Fn W K A V) (ω : W.Ω) (s : Seen W K A V) : Prop := ∀ p k, s.2 p = some (some k) → (F k p.1).val ω = p.2
theorem present_fit (p : A × V) {s : Seen W K A V} (h : Fit F ω s) : Fit F ω (L.present ω p s) := by
  intro q k e
  unfold Labeller.present at e; split at e
  · exact h q k e
  · by_cases i : q = p
    · subst i; simp only [update_self, Option.some.injEq] at e; exact L.fits _ _ _ _ _ e
    · simp only [update_of_ne i] at e; exact h q k e
end Present

namespace Scheme
variable (S : Scheme W K X M V) [Fintype Y] [Nonempty Y] (β : PMF B) (L : Labeller S.F) (ω : W.Ω)
/-- An invariant that reads only the table of the outer hash and the labels. -/
theorem ownerLaw_inv {I : (X × V → Option Y) → (Option X × V → Option (Option K)) → Prop}
    (out : ∀ T s p, I T s.2 → ∀ r ∈ (look p T).support, I r.2 (L.present ω (some p.1, p.2) s).2)
    (shw : ∀ T s pk, I T s.2 → I T (L.present ω (none, pk) s).2) (c : Act W.Z S.Z X V) (s : S.Real Y B)
    (h : I s.1.1 s.1.2.2.2) : ∀ r ∈ (S.ownerLaw β L ω c s).support, I r.2.1.1 r.2.1.2.2.2 := by
  intro r hr
  cases c with
  | world z => cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | hash z => obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h
  | out x v => obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact out _ _ (x, v) h u hu
  | «show» pk => cases (PMF.mem_support_pure_iff ..).1 hr; exact shw _ _ pk h
  | coin => obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h
theorem real_fit (A : S.Owner Y B) : ∀ r ∈ (S.ownRun β L A ω).support, Fit S.F ω r.2.1.2.2 :=
  lawWith_inv (Inv := fun s : S.Real Y B => Fit S.F ω s.1.2.2)
    (S.ownerLaw_inv β L ω (I := fun _ l => Fit S.F ω ([], l)) (fun _ s _ h _ _ => present_fit L ω _ (s := s) h)
      fun _ s _ h => present_fit L ω _ (s := s) h) _ fun _ _ h => by cases h

/-- The output is in the table, and the value and the ring's keys were presented. -/
def Shown (u : S.Sub × Y) (s : S.Real Y B) : Prop := s.1.1 (u.1.x, u.1.v) = some u.2 ∧
  (s.1.2.2.2 (some u.1.x, u.1.v)).isSome ∧ ∀ pk ∈ S.T.keys u.1.ring, (s.1.2.2.2 (none, pk)).isSome
theorem labelled_keep (p : Option X × V) (c : Act W.Z S.Z X V) (s : S.Real Y B) (h : (s.1.2.2.2 p).isSome) :
    ∀ r ∈ (S.ownerLaw β L ω c s).support, (r.2.1.2.2.2 p).isSome :=
  S.ownerLaw_inv β L ω (I := fun _ l => (l p).isSome) (fun _ s _ h _ _ => present_some L ω _ _ s h)
    (fun _ s _ h => present_some L ω _ _ s h) c s h
theorem shown_keep (u : S.Sub × Y) (c : Act W.Z S.Z X V) (s : S.Real Y B) (h : S.Shown u s) :
    ∀ r ∈ (S.ownerLaw β L ω c s).support, S.Shown u r.2 := fun r hr =>
  ⟨S.ownerLaw_inv β L ω (I := fun T _ => T (u.1.x, u.1.v) = some u.2) (fun T _ p h r hr => by
      by_cases e : (u.1.x, u.1.v) = p
      · subst e; rw [(mem_look hr).1, put_self, (mem_look hr).2 _ h]
      · rw [(mem_look hr).1, put_ne e, h]) (fun _ _ _ h => h) c s h.1 r hr,
    S.labelled_keep β L ω _ c s h.2.1 r hr, fun pk i => S.labelled_keep β L ω _ c s (h.2.2 pk i) r hr⟩
theorem announce_shown (u : S.Sub) (s : S.Real Y B) :
    ∀ r ∈ (lawWith (S.ownerLaw β L ω) (S.announce u) s).support, S.Shown r.1 r.2 := by
  intro r hr
  obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hr
  have keys := forall₂_left (mem_forEach (P := fun pk _ (s : S.Real Y B) => (s.1.2.2.2 (none, pk)).isSome)
    (fun pk _ => S.labelled_keep β L ω _) (fun pk s r hr => by
      rw [act, lawWith_call] at hr
      cases (PMF.mem_support_pure_iff ..).1 hr
      exact present_self ..) _ s a ha)
  rw [act, lawWith_call] at hb
  refine ⟨?_, ?_, fun pk i => S.labelled_keep β L ω _ (.out u.x u.v) _ (keys pk i).choose_spec.2 b hb⟩
  all_goals obtain ⟨e, he, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  · show e.2 _ = _
    rw [(mem_look he).1, put_self]
  · exact present_self ..
omit [Fintype Y] [Nonempty Y] in
theorem accept_leaves (u : S.Sub × Y) {h : (c : Act W.Z S.Z X V) → σ → PMF (Act.Reply S Y B c × σ)} (s : σ) :
    ∀ r ∈ (lawWith h (S.accept u) s).support, ∀ u' ∈ r.1, u' = u := by
  intro r hr u' e
  obtain ⟨a, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨b, -, hr⟩ := mem_lawWith_seq.1 hr
  cases mem_lawWith_pure.1 hr
  simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at e
  exact e.2.symm
theorem real_shown (A : S.Owner Y B) : ∀ r ∈ (S.ownRun β L A ω).support, ∀ u ∈ r.1, S.Shown u r.2 := by
  intro r hr u hu
  obtain ⟨a, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨c, hc, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨o, ho, e⟩ := List.mem_filterMap.1 hu
  obtain ⟨u', hu', e'⟩ := forall₂_right (mem_forEach (P := fun u o _ => ∀ u' ∈ o, u' = u) (fun _ _ _ _ h _ _ => h)
    (fun u s => S.accept_leaves u s) _ _ c hc) o ho
  cases e' u e
  obtain ⟨-, -, sh⟩ := forall₂_right (mem_forEach (P := fun _ u s => S.Shown u s) (fun _ u => S.shown_keep β L ω u)
    (S.announce_shown β L ω) _ _ b hb) u hu'
  exact lawWith_inv (S.shown_keep β L ω u) _ sh c hc
end Scheme

end Vrf.Ring
