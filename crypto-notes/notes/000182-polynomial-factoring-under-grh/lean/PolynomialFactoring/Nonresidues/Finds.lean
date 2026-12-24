import Shared.Complexity.PolyTime.Calculus.MoreLists

/-!
# Search problems

Two rules for algorithms that are specified by a property of their answer: branching on a test, and filling in a table
in which each entry is found from the earlier ones.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity

variable {α : Type} {e : α → Tree} {β : α → Type} [∀ a, Coded (β a)]

/-- Something with the property `P a` is found in polynomial time. -/
def Finds (e : α → Tree) (P : ∀ a, β a → Prop) : Prop := ∃ x : ∀ a, β a, PTime e x ∧ ∀ a, P a (x a)

theorem Finds.of_cases {P : ∀ a, β a → Prop} {c : α → Prop} (hc : PDec e c) (yes : Finds (sub e c) fun p => P p.1)
    (no : Finds (sub e fun a => ¬c a) fun p => P p.1) : Finds e P := by
  classical
  obtain ⟨x, hx, good⟩ := yes
  obtain ⟨y, hy, good'⟩ := no
  refine ⟨fun a => if h : c a then x ⟨a, h⟩ else y ⟨a, h⟩, .dite hc hx hy, fun a => ?_⟩
  dsimp only
  split_ifs with h
  exacts [good ⟨a, h⟩, good' ⟨a, h⟩]

/-- A list whose `i`th entry has the property `P i`. -/
abbrev Solutions {β : Type} (P : ℕ → β → Prop) : Type := {l : List β // ∀ i (h : i < l.length), P i l[i]}

def Solutions.push {β : Type} {P : ℕ → β → Prop} (l : Solutions P) (x : β) (hx : P l.1.length x) : Solutions P :=
  ⟨l.1 ++ [x], fun i h => by
    obtain lt | rfl : i < l.1.length ∨ i = l.1.length := Nat.lt_succ_iff_lt_or_eq.1 (by simpa using h)
    · simpa only [List.getElem_append_left lt] using l.2 i lt
    · simpa using hx⟩

/-- Let a sequence of problems have short solutions, and let each be easy for whoever can look up solutions of the
earlier ones. Then they are all easy. -/
theorem Finds.strong_induction (P : ∀ a, ℕ → β a → Prop) {blank : ∀ a, β a} {n : α → ℕ} (hblank : PTime e blank)
    (hn : PTime e n) (small : SmallIf e fun a x => ∃ i ≤ n a, P a i x)
    (step : ∀ {α' : Type} {e' : α' → Tree} (ρ : α' → α) (i : α' → ℕ) (x : ∀ a, ℕ → β (ρ a)),
      (PTree e' fun a => e (ρ a)) → PTime e' i → (PTime (ext e' fun _ => ℕ) fun p => x p.1 p.2) →
      (∀ a, ∀ j < i a, P (ρ a) j (x a j)) → Finds e' fun a => P (ρ a) (i a)) :
    Finds e fun a => P a (n a) := by
  have given : PTime (ext e fun a => Solutions (P a)) fun p => p.2.1 := PTime.var (ι := fun a => Solutions (P a))
  obtain ⟨next, time, correct⟩ := step (e' := ext e fun a => Solutions (P a)) Sigma.fst (fun p => p.2.1.length)
    (fun p j => p.2.1.getD j (blank p.1)) ptree_ext given.length (given.weaken.getD .var hblank.weaken.weaken)
    fun p j lt => by simpa [lt] using p.2.2 j lt
  let extend (a : α) (l : Solutions (P a)) : Solutions (P a) := l.push (next ⟨a, l⟩) (correct ⟨a, l⟩)
  let empty (a : α) : Solutions (P a) := ⟨[], nofun⟩
  have length (a : α) (i : ℕ) : ((extend a)^[i] (empty a)).1.length = i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact List.length_append.trans (congrArg (· + 1) ih)
  have table : PTime e fun a => ((extend a)^[n a + 1] (empty a)).1 := by
    obtain ⟨b, hb, le⟩ := small.list hn.succ.pbound
    refine PTime.iterate_of_invariant (f := extend) (z := empty) (P := fun a l => (enc l).size ≤ b a)
      ⟨b, hb, fun _ _ h => h⟩ (fun a i hi => le a _ ⟨(length a i).trans_le hi, fun x mem => ?_⟩)
      (given.append (time.cons .nil)) hn.succ (PTime.nil (β := β))
    obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem mem
    exact ⟨j, Nat.le_of_lt_succ ((lt.trans_eq (length a i)).trans_le hi), ((extend a)^[i] (empty a)).2 j lt⟩
  refine ⟨_, table.getD hn hblank, fun a => ?_⟩
  have lt := (Nat.lt_succ_self (n a)).trans_eq (length a (n a + 1)).symm
  rw [List.getD_eq_getElem _ _ lt]
  exact ((extend a)^[n a + 1] (empty a)).2 _ lt

end PolynomialFactoring
