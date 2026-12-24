import Garbling.Rejecting.Invariants
import Garbling.Common.Guessing

/-! # Nobody guesses a garbled circuit (the event (Guess) of Lemma 6.3) -/

noncomputable section
namespace Garbling.Rejecting
open Cryptography Classical

variable {α β : Type} {x : ℕ}

/-- `e` is valid for a circuit whose garbling is not among the queries `D`. -/
def Guessed (x : ℕ) (H : Table) (D : Finset Query) (e : GarbledPair) : Prop :=
  e.shape.Large x ∧ ∃ z, .garble z ∉ D ∧ e.ValidFor H z

/-- After the queries `D`, the algorithm asks a valid evaluation before anyone has asked the garbling. -/
def Guesses (x : ℕ) (H : Table) : Finset Query → QueryAlg Query Answer α → Prop
  | _, .ret _ => False
  | D, .ask q k => (∃ e, q = .eval e ∧ Guessed x H D e) ∨ Guesses x H (insert q D) (k (H q))

theorem guesses_map {H : Table} {D : Finset Query} (A : QueryAlg Query Answer α) (f : α → β) :
    Guesses x H D (A.map f) ↔ Guesses x H D A := by
  induction A generalizing D with
  | ret a => exact Iff.rfl
  | ask q k ih => exact or_congr_right (ih _)

variable {mode : Mode} {s : Finset Query} {read : Table → Finset Query}

/-- One garbled pair, chosen from the entries that have been read, is almost never a good guess. -/
theorem pr_guessed_le {f : Table → α} (reads : Reads f read) (pos : 0 < x) (names : α → GarbledPair → Prop)
    (unique : ∀ a e e', names a e → names a e' → e' = e) :
    ((tableOn mode s).pr fun H => ∃ e, names (f H) e ∧ Guessed x H (read H) e) ≤ 1 / (x : ℝ) ^ 18 := by
  have reads' : Reads (fun H => (first (names (f H))).elim (∅ : Finset GarbledPair) singleton) read := fun H H' h =>
    ⟨by simp only [(reads H H' h).1], (reads H H' h).2⟩
  have bound := reads'.pr_guess_le (mode := mode) (s := s) (k := 1) pos fun H => by cases first (names (f H)) <;> simp
  rw [Nat.cast_one] at bound
  refine le_trans (Law.pr_mono _ fun H ⟨e, named, guessed⟩ => ⟨e, ?_, guessed⟩) bound
  simp [first_eq_some named fun e' => unique _ e e' named]

/-- Nor is any of the next `k` queries of an algorithm. -/
theorem pr_guesses_le {A : Table → QueryAlg Query Answer α} (reads : Reads A read) (pos : 0 < x) {k : ℕ}
    (few : ∀ H, (A H).AtMost k) : ((tableOn mode s).pr fun H => Guesses x H (read H) (A H)) ≤ k / (x : ℝ) ^ 18 := by
  induction k generalizing A read with
  | zero =>
    refine (Law.pr_eq_zero _ fun H => ?_).le.trans (by simp)
    have := few H
    cases h : A H <;> simp_all [Guesses]
  | succ k ih =>
    let step (H : Table) (D : Finset Query) : QueryAlg Query Answer α → QueryAlg Query Answer α × Finset Query
      | .ret a => (.ret a, D)
      | .ask q k => (k (H q), insert q D)
    have now := pr_guessed_le (mode := mode) (s := s) reads pos (fun B e => ∃ k, B = .ask (.eval e) k) (by
      rintro _ e e' ⟨_, rfl⟩ ⟨_, ⟨⟩⟩; rfl)
    have later := ih (A := fun H => (step H (read H) (A H)).1) (read := fun H => (step H (read H) (A H)).2)
      (fun H H' h => by
        have ⟨same, same'⟩ := reads H H' fun q hq => h q (by cases e : A H <;> simp [step, e, hq])
        simp only [same, same'] at h ⊢
        cases e : A H with
        | ret a => exact ⟨rfl, rfl⟩
        | ask q k => exact ⟨congrArg k (h q (by simp [step, e])), rfl⟩)
      fun H => by
        have := few H
        cases e : A H with
        | ret a => simp [step]
        | ask q k => rw [e] at this; exact this _
    refine (Law.pr_le_add _ fun H h => ?_).trans ((add_le_add later now).trans (by push_cast; rw [add_div]))
    cases e : A H with
    | ret a => rw [e] at h; exact h.elim
    | ask q k =>
      rw [e] at h
      rcases h with ⟨pair, rfl, h⟩ | h
      exacts [.inr ⟨pair, ⟨k, rfl⟩, h⟩, .inl h]

variable {σ : Setting}

/-- The queries in the two lists. -/
def listed (ω : σ.Sample) (t : ℕ) : Finset Query :=
  Finset.univ.biUnion fun p => ((viewAt ω t p).known.map Prod.fst).toFinset

theorem mem_listed {ω : σ.Sample} {t : ℕ} {q : Query} : q ∈ listed ω t ↔ ∃ p r, (q, r) ∈ (viewAt ω t p).known := by
  simp [listed]

/-- The process has read only the entries in the two lists. -/
theorem reads_state (m : Party → σ.C.Mem) (t : ℕ) (f : State σ → (Party → View σ) → α) :
    Reads (fun H => f (state (H, m) t) (viewAt (H, m) t)) fun H => listed (σ := σ) (H, m) t := by
  intro H H' h
  have same (p) := view_local (H, m) t p (m := m p) (H := H) (H' := H') fun ⟨q, r⟩ mem =>
    (h q (mem_listed.2 ⟨p, r, mem⟩)).trans (agrees_view (H, m) t p (m p, H) _ mem)
  have states : state (σ := σ) (H', m) t = state (H, m) t :=
    state_eq_of_fits (H, m) t fun p => (same p).2 (consistent_state (H, m) t p).1
  have views : viewAt (σ := σ) (H', m) t = viewAt (H, m) t := funext fun p => by rw [viewAt, states]; exact (same p).1
  simp only [listed, states, views, and_self]

/-- In action number `t`, a party is about to examine or answer a guessed evaluation. -/
def GuessAt (ω : σ.Sample) (t : ℕ) : Prop :=
  (∃ e, (∃ p, (state ω t).action = .examine p e) ∧ Guessed σ.n ω.1 (listed ω t) e) ∨
    Guesses σ.n ω.1 (listed ω t) ((state ω t).board.task (viewAt ω t (state ω t).actor) (state ω t).action)

/-- One action examines at most one garbled pair, and asks at most `n`. -/
theorem pr_guessAt_le (t : ℕ) : σ.samples.pr (GuessAt · t) ≤ 1 / (σ.n : ℝ) ^ 18 + σ.n / (σ.n : ℝ) ^ 18 := by
  rw [Setting.samples, Law.pr_prod']
  refine Law.ex_le_const _ fun m => (Law.pr_or_le _ _ _).trans (add_le_add ?_ ?_)
  · exact pr_guessed_le (reads_state m t fun S _ => S.action) σ.n_pos (fun act e => ∃ p, act = .examine p e) (by
      rintro _ e e' ⟨_, rfl⟩ ⟨_, ⟨⟩⟩; rfl)
  · exact pr_guesses_le (reads_state m t fun S v => S.board.task (v S.actor) S.action) σ.n_pos fun _ =>
      Board.atMost_task (credit_view _ t _ (consistent_state _ t _).1) _

end Garbling.Rejecting
