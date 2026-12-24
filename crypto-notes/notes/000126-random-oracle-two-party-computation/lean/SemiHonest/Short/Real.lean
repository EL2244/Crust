import SemiHonest.Short.Eve

/-!
# The real execution

Given an augmented transcript, the real oracle is uniform among those that agree with Eve's table, subject to producing the
messages (`ex_real`). If two views have no query in common outside the table, then their weight is their real probability
(`apart_le_real`, Lemma 9.7).
-/

noncomputable section
namespace SemiHonest.Short
open Classical Finset

variable {Z I S M α β : Type} [Fintype Z] [Fintype I] [Nonempty I] {P : Setting Z I S M}

namespace State
variable (st : State P) (i : Bool)

/-- The mean of `φ` over two secrets and one oracle that agrees with the table, on the event that they produce the
messages. The first secret is that of the party `i`. -/
def real (φ : I × S → I × S → (Z → Bool) → ℝ) : ℝ :=
  P.secret.ex fun a => P.secret.ex fun b => st.notes.table.law.ex fun H =>
    if P.history i a b H st.history.length = st.history then φ a b H else 0

theorem real_swap (φ : I × S → I × S → (Z → Bool) → ℝ) : st.real (!i) φ = st.real i fun a b => φ b a := by
  simp only [real, P.history_swap]
  exact Law.ex_comm ..

theorem real_mono {φ ψ : I × S → I × S → (Z → Bool) → ℝ}
    (h : ∀ a b H, P.history i a b H st.history.length = st.history → φ a b H ≤ ψ a b H) : st.real i φ ≤ st.real i ψ :=
  Law.ex_mono _ fun a => Law.ex_mono _ fun b => Law.ex_mono _ fun H => by
    split_ifs with e; exacts [h a b H e, le_rfl]

/-- The message that really comes next. -/
def realMessage (a b : I × S) (H : Z → Bool) : M := st.message (if st.sender = i then a else b, H)

omit [Fintype Z] [Fintype I] [Nonempty I] in
theorem history_read_iff (m : M) (a b : I × S) (H : Z → Bool) :
    P.history i a b H (st.read m).history.length = (st.read m).history ↔
      P.history i a b H st.history.length = st.history ∧ st.realMessage i a b H = m := by
  simp only [read, List.length_append, List.length_singleton, Conversation.history, List.append_singleton_inj]
  exact and_congr_right fun e => by rw [e]; rfl

theorem sum_real_read [Fintype M] (φ : M → I × S → I × S → (Z → Bool) → ℝ) :
    ∑ m, (st.read m).real i (φ m) = st.real i fun a b H => φ (st.realMessage i a b H) a b H := by
  simp only [real, history_read_iff, notes_read, ← Law.ex_sum]
  refine Law.ex_congr _ fun a => Law.ex_congr _ fun b => Law.ex_congr _ fun H => ?_
  by_cases e : P.history i a b H st.history.length = st.history <;> simp [e]

variable [Fintype S]

/-- Eve's answers can be drawn as she asks, or the oracle can be drawn first. -/
theorem ex_real_advance (m : M) (φ : Notes Z → I × S → I × S → (Z → Bool) → ℝ) :
    ((st.phase m).lazily.ex fun τ => (st.advance m τ).real i (φ τ)) =
      (st.read m).real i fun a b H => ((st.phase m).against H).ex fun τ => φ τ a b H := by
  refine (Law.ex_comm ..).trans (Law.ex_congr _ fun a => (Law.ex_comm ..).trans (Law.ex_congr _ fun b => ?_))
  refine ((st.phase m).ex_against fun τ H =>
    if P.history i a b H (st.read m).history.length = (st.read m).history then φ τ a b H else 0).symm.trans ?_
  exact Law.ex_congr _ fun H => by split_ifs <;> simp

theorem sum_ex_real_advance [Fintype M] (φ : M → Notes Z → I × S → I × S → (Z → Bool) → ℝ) :
    (∑ m, (st.phase m).lazily.ex fun τ => (st.advance m τ).real i (φ m τ)) = st.real i fun a b H =>
      ((st.phase (st.realMessage i a b H)).against H).ex fun τ => φ (st.realMessage i a b H) τ a b H := by
  simp only [ex_real_advance, sum_real_read]

/-- The integral of `φ` over two independent worlds, the first for the party `i`. -/
def pairs (φ : World Z I S → World Z I S → ℝ) : ℝ :=
  ∑ w, st.chance i st.notes.table w * ∑ w', st.chance (!i) st.notes.table w' * φ w w'

theorem pairs_mono {φ ψ : World Z I S → World Z I S → ℝ} (h : ∀ w w', φ w w' ≤ ψ w w') : st.pairs i φ ≤ st.pairs i ψ := by
  unfold pairs
  gcongr with w _ w'
  exact h w w'

theorem pairs_add (φ ψ : World Z I S → World Z I S → ℝ) :
    (st.pairs i fun w w' => φ w w' + ψ w w') = st.pairs i φ + st.pairs i ψ := by
  simp only [pairs, mul_add, sum_add_distrib]

theorem pairs_swap (φ : World Z I S → World Z I S → ℝ) : st.pairs (!i) φ = st.pairs i fun w w' => φ w' w := by
  simp only [pairs, Bool.not_not, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

theorem sum_pairs_read [Fintype M] (φ : World Z I S → World Z I S → ℝ) : ∑ m, (st.read m).pairs i φ = st.pairs i φ := by
  have sender (φ) : ∑ m, (st.read m).pairs st.sender φ = st.pairs st.sender φ := by
    simp only [pairs, chance_read_sender, chance_read_receiver, notes_read]
    rw [sum_comm]
    exact sum_congr rfl fun w _ => by simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  obtain rfl | rfl := i.eq_or_eq_not st.sender
  · exact sender φ
  · simp only [pairs_swap, sender]

/-- **Lemma 9.7.** Two candidates with no query in common outside the table have as much real probability as weight. -/
theorem apart_le_real {u : World Z I S → α} {v : World Z I S → β}
    (hu : ∀ a, Local (P.queries i a st.history) fun H => u (a, H))
    (hv : ∀ b, Local (P.queries (!i) b st.history) fun H => v (b, H)) {φ : α → β → ℝ} (nonneg : ∀ u v, 0 ≤ φ u v) :
    (st.pairs i fun w w' => if st.queries i w ∩ st.queries (!i) w' ⊆ st.notes.table.dom then φ (u w) (v w') else 0) ≤
      st.real i fun a b H => φ (u (a, H)) (v (b, H)) := by
  simp only [pairs, sum_chance, real]
  refine Law.ex_mono _ fun a => ?_
  let ψ (x : Prop × α) (y : Prop × β) : ℝ := if x.1 ∧ y.1 then φ x.2 y.2 else 0
  have product (b) := st.notes.table.ex_eq_ex_ex (P.local_queries i a _) (P.local_queries (!i) b _)
    ((st.kept_local i a).map₂ (hu a) Prod.mk) ((st.kept_local (!i) b).map₂ (hv b) Prod.mk) ψ
  refine le_trans (le_of_eq ?_) ((P.secret.ex_congr product).ge.trans (Law.ex_mono _ fun b => Law.ex_mono _ fun H => ?_))
  · refine Eq.trans (Law.ex_congr _ fun H => ?_) (Law.ex_comm ..)
    by_cases kept : st.Kept i (a, H)
    · rw [ite_eq_left kept]
      refine Law.ex_congr _ fun b => Law.ex_congr _ fun G => ?_
      by_cases kept' : st.Kept (!i) (b, G) <;> simp [ψ, kept, kept', queries]
      congr
    · simp [ψ, kept]
  · have := nonneg (u (a, H)) (v (b, H))
    by_cases kept : st.Kept i (a, H) ∧ st.Kept (!i) (b, H)
    · rw [ite_eq_left ((P.history_eq_iff i a b st.history H).2 ⟨st.kept_follows kept.1, st.kept_follows kept.2⟩)]
      split_ifs <;> simp [ψ, kept, this]
    · split_ifs <;> simp [ψ, kept, this]

/-- Lemma 9.7 also holds once the sender has asked its queries for the next message. -/
theorem extended_apart_le_real [Fintype M] {u : World Z I S → α} {v : World Z I S → β}
    (hu : ∀ a, Local (fun H => st.extended i (a, H)) fun H => u (a, H))
    (hv : ∀ b, Local (fun H => st.extended (!i) (b, H)) fun H => v (b, H)) {φ : α → β → ℝ} (nonneg : ∀ u v, 0 ≤ φ u v) :
    (st.pairs i fun w w' =>
      if st.extended i w ∩ st.extended (!i) w' ⊆ st.notes.table.dom then φ (u w) (v w') else 0) ≤
      st.real i fun a b H => φ (u (a, H)) (v (b, H)) := by
  have each (m) := (st.read m).apart_le_real i (u := u) (v := v)
    (fun a => (hu a).mono fun H => (st.queries_read _ (a, H) m).ge)
    (fun b => (hv b).mono fun H => (st.queries_read _ (b, H) m).ge) nonneg
  have all := sum_le_sum (s := univ) fun m _ => each m
  simpa only [queries_read, notes_read, sum_real_read, sum_pairs_read] using all

end State

/-- The real execution, with Eve listening, in terms of the measure `ν`. -/
theorem Setting.ex_real [Fintype S] [Fintype M] (P : Setting Z I S M) (n : ℕ)
    (φ : Augmented Z M → I × S → I × S → (Z → Bool) → ℝ) :
    (P.ν n fun t => (P.state t).real false (φ t)) = P.secret.ex fun a => P.secret.ex fun b =>
      (unif (Z → Bool)).ex fun H => (P.eve H (P.history false a b H n)).ex fun t => φ t a b H := by
  induction n generalizing φ with
  | zero => simp [ν, State.real, state, initial, eve, Conversation.history]
  | succ n ih =>
    simp only [ν, state_snoc, Conversation.history, eve_snoc, Law.ex_bind, Law.ex_map]
    rw [← ih]
    refine P.ν_congr fun t len => ?_
    rw [State.sum_ex_real_advance _ _ fun m τ => φ (t ++ [(m, τ)])]
    refine Law.ex_congr _ fun a => Law.ex_congr _ fun b => Law.ex_congr _ fun H => ite_congr rfl (fun e => ?_) fun _ => rfl
    rw [length_history_state, len] at e
    simp only [State.realMessage, State.message, State.sender, length_history_state, len, e]

end SemiHonest.Short
