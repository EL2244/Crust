import Vrf.Ring.Proof.AnyKeyUnique
/-! # Theorem 1, part 2: the owner against the player -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
variable {W : Ideal.World} {K X M V Y B α : Type}

theorem look_lift {A A' : Type} [Fintype Y] [Nonempty Y] {T : A → Option Y} {O : A' → Option Y} {a : A} {a' : A'}
    (h : T a = O a') : Lift (fun r r' => r.1 = r'.1 ∧ r.2 = put T a r.1 ∧ r'.2 = put O a' r.1) (look a T) (look a' O) := by
  refine Lift.mono (Rel := fun r r' => r.1 = r'.1) ?_ fun r hr r' hr' e => ⟨e, (mem_look hr).1, e ▸ (mem_look hr').1⟩
  cases e : T a with
  | some b => rw [look_some e, look_some (h ▸ e)]; exact Lift.pure rfl
  | none => rw [look_none e, look_none (h ▸ e)]; exact Lift.same _ fun _ _ => rfl

namespace Scheme
variable (S : Scheme W K X M V) (L : Labeller S.F) (ω : W.Ω)
theorem trialKey_inj {s : Seen W K (Option X) V} (h : Fit S.F ω s) {a : Option X} {v v' : V}
    (e : trialKey s (a, v) = trialKey s (a, v')) : v = v' := by
  unfold trialKey at e
  rcases h1 : s.2 (a, v) with _ | _ | k <;> rcases h2 : s.2 (a, v') with _ | _ | k' <;> simp [h1, h2] at e
  any_goals exact e
  exact (h _ _ h1).symm.trans (e ▸ h _ _ h2)
theorem trialKey_congr {s s' : Seen W K (Option X) V} {p : Option X × V} (h : s.2 p = s'.2 p) : trialKey s p = trialKey s' p := by
  rw [trialKey, trialKey, h]

/-- The table of the outer hash is read from the trial game's function, and names are labels. -/
structure Mirror (T : X × V → Option Y) (s : Seen W K (Option X) V) (b : Board (K ⊕ V) X V Y B) : Prop where
  fit : Fit S.F ω s
  table : ∀ x v, T (x, v) = if (s.2 (some x, v)).isSome then b.O (trialKey s (some x, v), x) else none
  tried : ∀ k x, b.O (k, x) ≠ none → ∃ v, (s.2 (some x, v)).isSome ∧ k = trialKey s (some x, v)
  names : ∀ a, a ∈ b.names ↔ (s.2 (none, a.2)).isSome ∧ a.1 = trialKey s (none, a.2)
variable {S L ω} {T : X × V → Option Y} {s : Seen W K (Option X) V} {b : Board (K ⊕ V) X V Y B}
theorem Mirror.entry (h : S.Mirror ω T s b) (x : X) (v : V) :
    T (x, v) = b.O (trialKey (L.present ω (some x, v) s) (some x, v), x) := by
  rw [h.table]; split
  · rename_i i; rw [trialKey_congr (present_keeps L ω _ _ s i)]
  · rename_i i
    by_contra ne
    obtain ⟨v', j, e⟩ := h.tried _ _ (Ne.symm ne)
    rw [← trialKey_congr (present_keeps L ω (some x, v) _ s j)] at e
    cases S.trialKey_inj ω (present_fit L ω _ h.fit) e
    exact i j
theorem Mirror.out (h : S.Mirror ω T s b) (x : X) (v : V) (y : Y) (ev : List (Event X V Y B)) :
    S.Mirror ω (put T (x, v) y) (L.present ω (some x, v) s)
      ⟨put b.O (trialKey (L.present ω (some x, v) s) (some x, v), x) y, b.names, ev⟩ where
  fit := present_fit L ω _ h.fit
  table x' v' := by
    by_cases e : (x', v') = (x, v)
    · cases e; simp [present_self]
    · have ne : (some x', v') ≠ (some x, v) := fun i => e (by cases i; rfl)
      rw [put_ne e, h.table, present_ne L ω s ne, ← trialKey_congr (present_ne L ω s ne)]
      refine if_congr .rfl (put_ne fun i => ?_).symm rfl
      obtain ⟨i, rfl⟩ := Prod.mk.inj i
      exact e (by rw [S.trialKey_inj ω (present_fit L ω _ h.fit) i])
  tried k x' i := by
    by_cases e : (k, x') = (trialKey (L.present ω (some x, v) s) (some x, v), x)
    · cases e; exact ⟨v, present_self .., rfl⟩
    · obtain ⟨v', j, e⟩ := h.tried k x' (by simpa only [put_ne e] using i)
      exact ⟨v', present_some L ω _ _ s j, e.trans (trialKey_congr (present_keeps L ω _ _ s j)).symm⟩
  names a := by
    have ne : (none, a.2) ≠ (some x, v) := by simp
    rw [present_ne L ω s ne, trialKey_congr (present_ne L ω s ne)]; exact h.names a
theorem Mirror.show (h : S.Mirror ω T s b) (pk : V) (ev : List (Event X V Y B)) :
    S.Mirror ω T (L.present ω (none, pk) s) ⟨b.O, (trialKey (L.present ω (none, pk) s) (none, pk), pk) :: b.names, ev⟩ where
  fit := present_fit L ω _ h.fit
  table x v := by
    have ne : (some x, v) ≠ (none, pk) := by simp
    rw [present_ne L ω s ne, trialKey_congr (present_ne L ω s ne)]; exact h.table x v
  tried k x i := by
    obtain ⟨v, j, e⟩ := h.tried k x i
    exact ⟨v, present_some L ω _ _ s j, e.trans (trialKey_congr (present_keeps L ω _ _ s j)).symm⟩
  names a := by
    obtain ⟨k, pk'⟩ := a
    rw [List.mem_cons, h.names]
    by_cases e : pk' = pk
    · subst e
      simp only [Prod.mk.injEq, and_true, present_self, true_and, or_iff_left_iff_imp]
      exact fun ⟨i, j⟩ => j.trans (trialKey_congr (present_keeps L ω _ _ s i)).symm
    · have ne : (none, pk') ≠ ((none : Option X), pk) := by simpa using e
      simp only [Prod.mk.injEq, e, and_false, false_or, present_ne L ω s ne, trialKey_congr (present_ne L ω s ne)]

variable (S L ω) [Fintype Y] [Nonempty Y] (β : PMF B)
abbrev Play (Y B : Type) := Seen W K (Option X) V × Board (K ⊕ V) X V Y B × Tab S.RZ
def Plays (s : S.Real Y B) (t : S.Play Y B) : Prop :=
  s.1.2.2 = t.1 ∧ s.1.2.1 = t.2.1.events ∧ s.2 = t.2.2 ∧ S.Mirror ω s.1.1 t.1 t.2.1
theorem player_step (c : Act W.Z S.Z X V) (s : S.Real Y B) (t : S.Play Y B) (h : S.Plays ω s t) :
    Lift (fun r r' => r.1 = r'.1 ∧ S.Plays ω r.2 r'.2) (S.ownerLaw β L ω c s)
      (under (side (board β) S.ν) (S.playerHost L ω) c t) := by
  obtain ⟨⟨T, ev, sn⟩, tab⟩ := s
  obtain ⟨sn', b, tab'⟩ := t
  simp only [Plays] at h
  obtain ⟨rfl, rfl, rfl, h⟩ := h
  cases c with
  | world z =>
    simp only [ownerLaw, under, playerHost, lawWith_pure, PMF.pure_map]
    exact Lift.pure ⟨rfl, rfl, rfl, rfl, h.fit, h.table, h.tried, h.names⟩
  | hash z =>
    simp only [ownerLaw, under, playerHost, lawWith_map, lawWith_call, side, PMF.map_comp]
    exact Lift.same _ fun _ _ => ⟨rfl, rfl, rfl, rfl, h⟩
  | out x v =>
    simp only [ownerLaw, under, playerHost, lawWith_map, lawWith_call, side, board, PMF.map_comp]
    refine Lift.map ((look_lift (h.entry (L := L) x v)).mono fun r _ r' _ ⟨e1, e2, e3⟩ => ⟨e1, rfl, ?_, rfl, ?_⟩)
    · exact e1 ▸ rfl
    · have := h.out (L := L) x v r.1 (.tried x r'.1 :: b.events)
      rw [← e2, ← e3] at this
      exact this
  | «show» pk =>
    simp only [ownerLaw, under, playerHost, lawWith_map, lawWith_call, side, board, PMF.pure_map]
    exact Lift.pure ⟨trivial, rfl, rfl, rfl, h.show pk _⟩
  | coin =>
    simp only [ownerLaw, under, playerHost, lawWith_map, lawWith_call, side, board, PMF.map_comp]
    exact Lift.same _ fun _ _ => ⟨rfl, rfl, rfl, rfl, h.fit, h.table, h.tried, h.names⟩

variable (Φ : Goal X V Y B) (A : S.Owner Y B)
theorem good_le_trial : S.owned β L A (fun _ l s => Φ s.2.1 (S.outputs l) ∧ ∀ u ∈ l, S.Labelled u.1 s.2.2.2) ≤
    trial β Φ (S.player L A) := by
  rw [owned_eq, trial_eq, player, mean_lawWith_sample_seq]
  refine ENNReal.toReal_mono (mean_mean_ne_top _ _ _) (mean_mono _ fun ω _ => ?_)
  rw [lawWith_aside, mean_map, mean_lawWith_map, lawWith_under, mean_map]
  refine ((Lift.run (S.player_step L ω β) (S.accepted A) ⟨rfl, rfl, rfl, ?_⟩).mono
    (Rel₂ := fun r r' => (r.1 = r'.1 ∧ S.Plays ω r.2 r'.2) ∧ ∀ u ∈ r.1, S.Shown u r.2)
    fun r hr _ _ i => ⟨i, S.real_shown β L ω A r hr⟩).event fun r r' ⟨⟨e, es, ee, _, h⟩, sh⟩ ⟨win, good⟩ => ?_
  · exact ⟨fun _ _ h => (by cases h), by simp, by simp, by simp⟩
  refine ⟨⟨fun a ha b hb => ?_, fun o ho => ?_⟩, e ▸ ee ▸ win⟩
  · rw [((h.names a).1 ha).2, ((h.names b).1 hb).2]
    exact ⟨S.trialKey_inj ω h.fit, fun i => i ▸ rfl⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ho
    obtain ⟨pk, hp, k, h1, h2⟩ := good u (e ▸ hu)
    rw [es] at h1 h2
    refine ⟨(.inl k, pk), (h.names _).2 ⟨by simp [h1], by simp [trialKey, h1]⟩, hp, ?_⟩
    have := (sh u (e ▸ hu)).1
    rw [h.table, if_pos (by simp [h2])] at this
    simpa [trialKey, h2] using this

/-- Labels are no part of any answer. -/
theorem reaches_eq : S.reaches β Φ A ≤ S.owned β L A fun _ l s => Φ s.2.1 (S.outputs l) := by
  rw [reaches, owned_eq, owned_eq]
  refine ENNReal.toReal_mono (mean_mean_ne_top _ _ _) (mean_mono _ fun ω _ => ?_)
  refine (Lift.run (Inv := fun s t : S.Real Y B => s.1.1 = t.1.1 ∧ s.1.2.1 = t.1.2.1 ∧ s.2 = t.2) (fun c s t h => ?_) _
    ⟨rfl, rfl, rfl⟩).event fun r r' ⟨e, _, e', _⟩ w => e ▸ e' ▸ w
  obtain ⟨⟨T, ev, sn⟩, tab⟩ := s
  obtain ⟨⟨T', ev', sn'⟩, tab'⟩ := t
  obtain ⟨rfl, rfl, rfl⟩ := h
  cases c
  all_goals first | exact Lift.pure ⟨rfl, rfl, rfl, rfl⟩ | exact Lift.same _ fun _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem reaches_le : S.reaches β Φ A ≤
    trial β Φ (S.player L A) + S.Γ.simExt S.env (S.extR β A) + stray S.T (S.strayR β A) + com L (S.comR β A) := by
  have h1 := S.good_le_trial L β Φ A
  have h2 := S.not_good β L A
  refine (S.reaches_eq L β Φ A).trans (le_trans ?_ ((add_le_add h1 h2).trans (le_of_eq (by ring))))
  rw [owned_eq, owned_eq, owned_eq]
  refine toReal_le_add (mean_mean_ne_top _ _ _) (mean_mean_ne_top _ _ _) ?_
  rw [← mean_add]
  refine mean_mono _ fun ω _ => le_trans (mean_ind_mono _ fun r _ w => ?_) (mean_ind_or_le ..)
  by_cases g : ∀ u ∈ r.1, S.Labelled u.1 r.2.1.2.2.2
  · exact .inl ⟨w, g⟩
  · exact .inr (by simpa using g)
end Scheme

end Vrf.Ring
