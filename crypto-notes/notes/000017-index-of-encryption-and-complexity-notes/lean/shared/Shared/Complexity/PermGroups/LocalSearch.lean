import Shared.Complexity.PolyTime.Calculus.MoreLists

/-!
# Local search

Most algorithms for permutation groups have the form "as long as there is an improvement, make one". This file proves
once that such a loop runs in polynomial time.
-/

noncomputable section

namespace Complexity

variable {α : Type} {e : α → Tree} {S : α → Type} [∀ a, Coded (S a)] {P : ∀ a, S a → Prop}

theorem SmallIf.bounded_subtype (h : SmallIf e P) : Bounded e fun a => {s // P a s} :=
  h.imp fun _ h => ⟨h.1, fun a s => h.2 a s.1 s.2⟩

theorem SmallIf.finset_card_le {n : α → ℕ} (hn : PBound e n) (h : Bounded e S) :
    SmallIf e fun a (s : Finset (S a)) => s.card ≤ n a :=
  (SmallIf.length_le hn h).imp fun _ h => ⟨h.1, fun a s hs => h.2 a (sorted s) ((length_sorted s).trans_le hs)⟩

/-- If every move keeps the invariant `P` and lowers a polynomially bounded rank, then a state without moves is reached
in polynomial time. -/
theorem SmallIf.local_search (small : SmallIf e P) (start : ∀ a, S a) (moves : ∀ a, S a → Finset (S a))
    (rank : ∀ a, S a → ℕ) (hstart : PTime e start)
    (hmoves : PTime (sub (ext e S) fun p => P p.1 p.2) fun p => moves p.1.1 p.1.2)
    (short : PBound e fun a => rank a (start a)) (inv : ∀ a, P a (start a))
    (step : ∀ a s, P a s → ∀ t ∈ moves a s, P a t ∧ rank a t < rank a s) :
    ∃ s : ∀ a, S a, PTime e s ∧ ∀ a, P a (s a) ∧ moves a (s a) = ∅ := by
  have first (a s) :
      (sorted (moves a s)).headD s ∈ moves a s ∨ moves a s = ∅ ∧ (sorted (moves a s)).headD s = s := by
    cases h : sorted (moves a s) with
    | nil => exact .inr ⟨Finset.card_eq_zero.1 (by rw [← length_sorted, h]; rfl), rfl⟩
    | cons t l => exact .inl (mem_sorted.1 (by simp [h]))
  let next (a) (s : {s // P a s}) : {s // P a s} := ⟨(sorted (moves a s.1)).headD s.1,
    (first a s.1).elim (fun h => (step a _ s.2 _ h).1) fun h => by rw [h.2]; exact s.2⟩
  have hnext : PTime (ext e fun a => {s // P a s}) fun p => next p.1 p.2 :=
    PTime.subtypeMk (.headD (hmoves.pull (fun p : Σ a, {s // P a s} => ⟨⟨p.1, p.2.1⟩, p.2.2⟩) .self).sorted
      PTime.var.subtypeVal)
  have stuck (a n) (s : {s // P a s}) (le : rank a s.1 ≤ n) : moves a ((next a)^[n] s).1 = ∅ := by
    induction n generalizing s with
    | zero => exact (first a s.1).elim (fun h => absurd (step a _ s.2 _ h).2 (by omega)) (·.1)
    | succ n ih =>
      obtain h | h := first a s.1
      · exact ih (next a s) (Nat.le_of_lt_succ ((step a _ s.2 _ h).2.trans_le le))
      · rw [Function.iterate_fixed (show next a s = s from Subtype.ext h.2), h.1]
  obtain ⟨n, hn, le⟩ := short.exists_ptime
  exact ⟨_, (PTime.iterate (f := next) small.bounded_subtype hnext hn (hstart.subtypeMk (h := inv))).subtypeVal,
    fun a => ⟨Subtype.property _, stuck a _ _ (le a)⟩⟩

end Complexity
