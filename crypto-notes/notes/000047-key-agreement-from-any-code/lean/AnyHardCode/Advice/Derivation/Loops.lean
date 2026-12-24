import AnyHardCode.Tactic.Derive
import AnyHardCode.Tactic.Efficient

/-! # Search and induction inside a derivation

Where a proof says "choose an index such that", the parties try all indices. Where it goes by induction on a rank, they keep a
disjunction of the cases that are still open, and treat all of them side by side. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Finset

open Classical in
/-- The first index with a given property. -/
@[efficient] def search {ι : Type} [Fintype ι] [Coded ι] (p : ι → Prop) (h : ∃ i, p i) : {i // p i} :=
  ⟨((allOf ι).find? fun i => decide (p i)).get (by simpa using h),
    of_decide_eq_true (List.find?_some (p := fun i => decide (p i)) (Option.some_get _).symm)⟩

variable {F ι : Type} [Field F] [Fintype F] [Coded F] [Fintype ι] [Coded ι]

/-- Induction on a rank: each case gives `Θ`, or leads to cases of lower rank. -/
@[efficient] def descend (Γ Θ : Line F) (A : ι → Line F) (rank : ι → ℕ)
    (step : ∀ i, Γ ⋏ A i ⊢ (⋁ j : {j // rank j < rank i}, A j.1) ⋎ Θ) : Γ ⋏ (⋁ i, A i) ⊢ Θ :=
  let after (k : ℕ) := Γ ⋏ ((⋁ i : {i // rank i + k ≤ univ.sup rank}, A i.1) ⋎ Θ)
  let start : Γ ⋏ (⋁ i, A i) ⊢ after 0 := derive context & some =>
    context & some.cases fun i known => .inl (.intro ⟨i, le_sup (mem_univ i)⟩ known)
  let next (k : ℕ) : after k ⊢ after (k + 1) := derive context & state =>
    context & state.elim (fun some => some.cases fun i known => (step i.1 ⟮context, known⟯).elim
      (fun lower => lower.cases fun j known => .inl (.intro ⟨j.1, by linarith [i.2, j.2]⟩ known)) .inr) .inr
  start ≫ .iterate after (univ.sup rank + 1) (fun k => next k) ≫ right ≫
    either (absent _ _ Θ fun _ _ sum => (Gate.shares_any.1 sum).symm.trans (sum_eq_zero fun i => by linarith [i.2])) (.refl Θ)

/-- The same with a conjunction of what is known so far: each line follows from those of lower rank. -/
@[efficient] def ascend (Γ : Line F) (A : ι → Line F) (rank : ι → ℕ)
    (step : ∀ i, Γ ⋏ (⋀ j : {j // rank j < rank i}, A j.1) ⊢ A i) (i : ι) : Γ ⊢ A i :=
  let below (r : ℕ) := Γ ⋏ ⋀ j : {j // rank j < r}, A j.1
  let start : Γ ⊢ below 0 := derive given => given & .all fun j => given.cast (absurd j.2 (Nat.not_lt_zero _))
  let next (r : ℕ) : below r ⊢ below (r + 1) := derive given & earlier =>
    given & .all fun j => step j.1 ⟮given, .all fun k : {k // rank k < rank j.1} => earlier.at ⟨k.1, by omega⟩⟯
  start ≫ .iterate below (rank i + 1) (fun r => next r) ≫ derive _ & all => all.at ⟨i, Nat.lt_succ_self _⟩

end AnyHardCode.Advice
