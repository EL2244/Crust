import Shared.Complexity.PolyTime.Calculus.Matrix

/-!
# Loops that make progress

Long division, Euclid's algorithm, Berlekamp's algorithm and Shoup's construction have the same shape: while the work is
not done, take a step that keeps an invariant and lowers a rank. Such a loop takes polynomial time.
-/

namespace AffineExtractors

open Complexity

variable {α : Type*} {e : α → Tree}

/-- An object with the property `Spec` can be found in polynomial time. -/
def Finds (e : α → Tree) {β : α → Type} [∀ a, Coded (β a)] (Spec : ∀ a, β a → Prop) : Prop :=
  ∃ x : ∀ a, β a, PTime e x ∧ ∀ a, Spec a (x a)

/-- A loop reaches a state that is done in polynomial time, if its states are short and its rank starts at a polynomial.
The last four hypotheses say that the parts of the loop take polynomial time themselves. -/
theorem finds_by_descent {β : Type} [Coded β] {Inv : α → β → Prop} (Done : α → β → Prop) (rank : α → β → ℕ)
    (start : α → β) (next : (Σ a, {s // Inv a s}) → β) (init : ∀ a, Inv a (start a))
    (step : ∀ a s h, ¬Done a s → Inv a (next ⟨a, s, h⟩) ∧ rank a (next ⟨a, s, h⟩) < rank a s)
    (small : SmallIf e Inv) (test : PDec (ext e fun a => {s // Inv a s}) fun x => Done x.1 x.2.val := by polytime)
    (hstart : PTime e start := by polytime) (hrank : PTime e fun a => rank a (start a) := by polytime)
    (hnext : PTime (ext e fun a => {s // Inv a s}) next := by polytime) :
    Finds e fun a s => Inv a s ∧ Done a s := by
  classical
  let move (a) (s : {s // Inv a s}) : {s // Inv a s} :=
    ⟨if Done a s.val then s.val else next ⟨a, s⟩, by split_ifs with h; exacts [s.2, (step a _ _ h).1]⟩
  have ends (a t) (s : {s // Inv a s}) (h : ¬Done a s.val → rank a s.val < t) : Done a ((move a)^[t] s).val := by
    induction t generalizing s with
    | zero => simpa using h
    | succ t ih =>
      refine ih _ ?_
      by_cases done : Done a s.val
      · simp [move, done]
      · simp only [move, ite_eq_right done]
        exact fun _ => (step a _ s.2 done).2.trans_le (Nat.le_of_lt_succ (h done))
  have bounded : Bounded e fun a => {s // Inv a s} := small.imp fun _ h => ⟨h.1, fun a s => h.2 a s.1 s.2⟩
  have hmove : PTime (ext e fun a => {s // Inv a s}) fun x => move x.1 x.2 :=
    .subtypeMk (.ite test PTime.var.subtypeVal hnext)
  exact ⟨_, (PTime.iterate bounded hmove hrank.succ (.subtypeMk (h := init) hstart)).subtypeVal,
    fun a => ⟨Subtype.property _, ends a _ _ fun _ => Nat.lt_succ_self _⟩⟩

end AffineExtractors
