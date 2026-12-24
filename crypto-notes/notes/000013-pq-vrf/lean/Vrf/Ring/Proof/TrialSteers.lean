import Vrf.Ring.Proof.TrialBase
/-! # Keys that are fixed before an input -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function
open scoped ENNReal
variable {T X V Y B : Type}

/-- The events tell what the table and the names hold. -/
structure Board.Told (s : Board T X V Y B) : Prop where
  tried : ∀ t x, s.O (t, x) ≠ none → ∃ y, .tried x y ∈ s.events
  named : ∀ pk, .shown pk ∈ s.events ↔ ∃ t, (t, pk) ∈ s.names
/-- The board has grown from `s`. -/
def Board.After (s s' : Board T X V Y B) : Prop := (∃ late, s'.events = late ++ s.events) ∧ s.names ⊆ s'.names

/-- A coin is fixed by the number of coins before it. -/
theorem split_coin {l l' e e' : List (Event X V Y B)} {b b' : B} (h : l ++ .coin b :: e = l' ++ .coin b' :: e')
    (he : coins e = coins e') : b = b' ∧ e = e' := by
  rcases List.append_eq_append_iff.1 h with ⟨m, -, h⟩ | ⟨m, -, h⟩
  · cases m with
    | nil => simpa using h
    | cons a m => simp [(List.cons.inj h).2, coins] at he; omega
  · cases m with
    | nil => simpa [eq_comm] using h
    | cons a m => simp [(List.cons.inj h).2, coins] at he; omega

variable [Fintype Y] [Nonempty Y] (β : PMF B)
theorem told_step (c : Move T X V) (s : Board T X V Y B) (h : s.Told) : ∀ r ∈ (board β c s).support, r.2.Told := by
  intro r hr
  cases c with
  | «try» t x =>
    simp only [board, PMF.support_map] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    refine ⟨fun t' x' e => ?_, fun pk => by simpa using h.named pk⟩
    by_cases i : (t', x') = (t, x)
    · cases i; exact ⟨u.1, by simp⟩
    · have : u.2 (t', x') = s.O (t', x') := by rw [(mem_look hu).1, put_ne i]
      obtain ⟨y, hy⟩ := h.tried t' x' (this ▸ e)
      exact ⟨y, List.mem_cons_of_mem _ hy⟩
  | «show» t pk =>
    simp only [board, PMF.support_pure] at hr
    cases hr
    refine ⟨fun t' x' e => (h.tried t' x' e).imp fun _ => List.mem_cons_of_mem _, fun pk' => ?_⟩
    simp only [List.mem_cons, Event.shown.injEq, h.named, Prod.mk.injEq]
    exact ⟨fun i => i.elim (fun e => ⟨t, .inl ⟨rfl, e⟩⟩) fun ⟨t', e⟩ => ⟨t', .inr e⟩,
      fun ⟨t', i⟩ => i.elim (fun e => .inl e.2) fun e => .inr ⟨t', e⟩⟩
  | coin =>
    simp only [board, PMF.support_map] at hr
    obtain ⟨b, -, rfl⟩ := hr
    exact ⟨fun t' x' e => (h.tried t' x' e).imp fun _ => List.mem_cons_of_mem _, fun pk => by simpa using h.named pk⟩
theorem after_step (s₀ : Board T X V Y B) (c : Move T X V) (s : Board T X V Y B) (h : s₀.After s) :
    ∀ r ∈ (board β c s).support, s₀.After r.2 := by
  intro r hr
  obtain ⟨⟨late, e⟩, hn⟩ := h
  cases c with
  | «try» t x =>
    simp only [board, PMF.support_map] at hr
    obtain ⟨u, -, rfl⟩ := hr
    exact ⟨⟨_ :: late, congrArg (List.cons _) e⟩, hn⟩
  | «show» t pk =>
    simp only [board, PMF.support_pure] at hr
    cases hr
    exact ⟨⟨_ :: late, congrArg (List.cons _) e⟩, List.subset_cons_of_subset _ hn⟩
  | coin =>
    simp only [board, PMF.support_map] at hr
    obtain ⟨b, -, rfl⟩ := hr
    exact ⟨⟨_ :: late, congrArg (List.cons _) e⟩, hn⟩

variable {m c : ℕ} {input : B → X} {A : List (Event X V Y B) → B → Finset Y} {p : ℝ}
/-- After the coin that counts. -/
theorem steers_late (hA : ∀ e b, ((A e b).card : ℝ) ≤ p * Fintype.card Y) (P : Player T X V Y B (List (Output X V Y)))
    (s : Board T X V Y B) (hs : s.Told) (no : coins s.events = m) (b : B) :
    mean (lawWith (board β) P { s with events := .coin b :: s.events })
      (fun r => ind (r.2.Fair r.1 ∧ steers m c input A r.2.events r.1)) ≤ c * .ofReal p := by
  set s₀ : Board T X V Y B := { s with events := .coin b :: s.events }
  have told : s₀.Told :=
    ⟨fun t' x' e => (hs.tried t' x' e).imp fun _ => List.mem_cons_of_mem _, fun pk => by simpa [s₀] using hs.named pk⟩
  have fin : {pk | Event.shown pk ∈ s.events}.Finite :=
    (s.events.finite_toSet.preimage (f := Event.shown) fun _ _ _ _ e => by cases e; rfl)
  choose κ hκ using fun pk : fin.toFinset => (hs.named pk.1).1 (fin.mem_toFinset.1 pk.2)
  have inv := fun r hr => And.intro (lawWith_inv (told_step β) P told r hr)
    (lawWith_inv (after_step β s₀) P ⟨⟨[], rfl⟩, List.Subset.refl _⟩ r hr)
  by_cases good : (∀ y, .tried (input b) y ∉ s.events) ∧ {pk | Event.shown pk ∈ s.events}.ncard ≤ c
  · have step := mean_lawWith_le_potential (h := board (T := T) (X := X) (V := V) (Y := Y) β)
      (Ψ := fun u => ∑ pk : fin.toFinset, hitWeight (A s.events b) (.ofReal p) (u.O (κ pk, input b))) (fun c u => by
        cases c with
        | «try» t x =>
          simp only [board, mean_map, mean_sum]
          exact Finset.sum_le_sum fun pk _ => mean_weight (hA _ _) _ _ _
        | «show» t pk => simp [board]
        | coin => simp [board]) P s₀
    refine le_trans (mean_mono _ fun r hr => ?_) (step.trans ?_)
    · by_cases w : r.2.Fair r.1 ∧ steers m c input A r.2.events r.1
      · obtain ⟨⟨names, vals⟩, late, b', early, e, no', -, sub, -, o, ho, hx, hy⟩ := w
        obtain ⟨told', ⟨late', e'⟩, hn⟩ := inv r hr
        obtain ⟨rfl, rfl⟩ := split_coin (e'.symm.trans e) (no.trans no'.symm)
        obtain ⟨a, ha, -, hO⟩ := vals o ho
        have shown : .shown a.2 ∈ s.events := by
          have := (told'.named a.2).2 ⟨a.1, ha⟩
          simp only [e, List.mem_append, List.mem_cons, reduceCtorEq, false_or] at this
          exact this.elim (sub _) id
        let pk : fin.toFinset := ⟨a.2, fin.mem_toFinset.2 shown⟩
        refine (ind_le_one _).trans (le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun pk : fin.toFinset =>
          hitWeight (A s.events b) (.ofReal p) (r.2.O (κ pk, input b))) (fun _ _ => zero_le) (Finset.mem_univ pk)))
        rw [← show a.1 = κ pk from (names a ha (κ pk, a.2) (hn (hκ pk))).2 rfl, ← hx, hO]
        exact (ind_pos hy).symm
      · rw [ind_neg w]; exact zero_le
    · have : ∀ t, s₀.O (t, input b) = none := fun t => by
        by_contra h; obtain ⟨y, hy⟩ := hs.tried t _ h; exact good.1 y hy
      simp only [this, hitWeight, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      gcongr
      exact (Set.ncard_eq_toFinset_card _ fin) ▸ good.2
  · refine mean_le _ fun r hr => ?_
    rw [ind_neg]; · exact zero_le
    rintro ⟨-, late, b', early, e, no', fresh, -, few, -⟩
    obtain ⟨-, ⟨late', e'⟩, -⟩ := inv r hr
    obtain ⟨rfl, rfl⟩ := split_coin (e'.symm.trans e) (no.trans no'.symm)
    exact good ⟨fresh, few⟩

theorem steers_early (hA : ∀ e b, ((A e b).card : ℝ) ≤ p * Fintype.card Y) (P : Player T X V Y B (List (Output X V Y)))
    (s : Board T X V Y B) (hs : s.Told) (no : coins s.events ≤ m) :
    mean (lawWith (board β) P s) (fun r => ind (r.2.Fair r.1 ∧ steers m c input A r.2.events r.1)) ≤ c * .ofReal p := by
  induction P generalizing s with
  | ret l =>
    refine (mean_pure _ _).le.trans ?_
    rw [ind_neg]; · exact zero_le
    rintro ⟨-, late, b, early, e, h, -⟩
    simp [show s.events = _ from e, coins] at no h
    omega
  | draw q k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b s hs no)
  | ask v k ih =>
    refine (mean_bind _ _ _).le.trans (mean_le _ fun r hr => ?_)
    have told := told_step β v s hs r hr
    cases v with
    | «try» t x =>
      refine ih _ _ told ?_
      simp only [board, PMF.support_map] at hr
      obtain ⟨u, -, rfl⟩ := hr
      simpa [coins] using no
    | «show» t pk =>
      refine ih _ _ told ?_
      simp only [board, PMF.support_pure] at hr
      cases hr
      simpa [coins] using no
    | coin =>
      simp only [board, PMF.support_map] at hr
      obtain ⟨b, -, rfl⟩ := hr
      rcases no.eq_or_lt with no | no
      · exact steers_late β hA _ s hs no b
      · exact ih _ _ told (by simpa [coins] using no)

theorem trialSteers : TrialSteers := by
  intro T X V Y B _ _ β m c input A p P hA
  obtain ⟨b, -⟩ := β.support_nonempty
  have hp := dens_nonneg (hA [] b)
  rw [trial_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (steers_early β hA P _ ⟨by simp, by simp⟩ (by simp [coins])).trans (le_of_eq ?_)
  simp [ENNReal.ofReal_mul]

end Vrf.Ring
