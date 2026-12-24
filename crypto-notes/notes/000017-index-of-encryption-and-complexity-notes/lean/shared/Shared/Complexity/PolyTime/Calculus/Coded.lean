import Shared.Complexity.PolyTime.Calculus.Order

/-! Polynomial time in the calculus, for families of values, of predicates and of index types. -/

noncomputable section

namespace Complexity

universe u v

section Instances
variable {β γ : Type} [Coded β] [Coded γ]

theorem nodup_sorted (s : Finset β) : (sorted s).Nodup := by simp [sorted]
@[simp] theorem length_sorted (s : Finset β) : (sorted s).length = s.card := by simp [sorted]
@[simp] theorem toFinset_sorted [DecidableEq β] (s : Finset β) : (sorted s).toFinset = s := by ext; simp
theorem allOf_eq [Fintype β] : allOf β = sorted Finset.univ := by
  unfold allOf
  congr!
theorem nodup_allOf [Finite β] : (allOf β).Nodup := nodup_sorted _
@[simp] theorem length_allOf [Finite β] : (allOf β).length = Nat.card β := by
  have := Fintype.ofFinite β
  rw [allOf_eq, length_sorted, Finset.card_univ, Nat.card_eq_fintype_card]
@[to_additive] theorem prod_map_sorted {M : Type} [CommMonoid M] (s : Finset β) (f : β → M) :
    ((sorted s).map f).prod = ∏ x ∈ s, f x := by
  classical
  rw [← List.prod_toFinset f (nodup_sorted s), toFinset_sorted]
/-- The codes increase along the sorted list. -/
theorem pairwise_sorted (s : Finset β) : (sorted s).Pairwise fun x y => enc x ≤ enc y :=
  letI := codeOrder β
  s.pairwise_sort (· ≤ ·)

/-- A code for an arbitrary finite type. -/
@[reducible] noncomputable def Coded.ofFinite (β : Type) [Finite β] : Coded β :=
  .comap (Finite.equivFin β) (Finite.equivFin β).injective

end Instances

variable {α : Type u}

/-- Given the code `e a`, the value `f a` is computable in polynomial time. -/
def PTime (e : α → Tree) {β : α → Type} [∀ a, Coded (β a)] (f : ∀ a, β a) : Prop := PTree e fun a => enc (f a)

open Classical in
/-- Polynomial-time decidability of a predicate. -/
def PDec (e : α → Tree) (p : α → Prop) : Prop := PTime e fun a => decide (p a)

/-- The list of all elements of each finite type is computable in polynomial time. -/
def Listed (e : α → Tree) (ι : α → Type) [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] : Prop := PTime e fun a => allOf (ι a)

/-- The codes of the values are polynomial in size; the code of the parameters is not required to determine
the values. -/
abbrev PSize (e : α → Tree) {β : α → Type} [∀ a, Coded (β a)] (f : ∀ a, β a) : Prop :=
  PBound e fun a => (enc (f a)).size

/-- A polynomial bound holds for the code size of every element of the types. -/
def Bounded (e : α → Tree) (β : α → Type) [∀ a, Coded (β a)] : Prop :=
  ∃ b, PBound e b ∧ ∀ a (x : β a), (enc x).size ≤ b a

/-- The code of the parameters with one more variable adjoined. -/
def ext (e : α → Tree) (ι : α → Type) [∀ a, Coded (ι a)] : (Σ a, ι a) → Tree := fun p => .node (e p.1) (enc p.2)

/-- The code on those parameters that satisfy a condition. -/
def sub (e : α → Tree) (c : α → Prop) : {a // c a} → Tree := fun p => e p.1

end Complexity
