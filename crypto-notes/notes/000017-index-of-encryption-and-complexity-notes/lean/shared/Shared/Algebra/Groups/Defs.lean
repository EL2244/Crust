import Mathlib

/-!
# Groups and permutations: definitions

The number of cycles of a permutation, word length, and the diameter of a group with respect to a set of generators.
-/

/-- The number of cycles of a permutation of a finite set, where a fixed point counts as a cycle. It is the number of parts of
`σ.partition` (`Equiv.Perm.numCycles_eq_card_parts`). -/
noncomputable def Equiv.Perm.numCycles {α : Type*} [Finite α] (σ : Perm α) : ℕ :=
  (Set.range fun x => {y | σ.SameCycle x y}).ncard

namespace Group

variable {G : Type*} [Group G]

/-- The products of at most `r` factors, each of which is an element of `S` or the inverse of one. -/
def wordBall (S : Set G) (r : ℕ) : Set G :=
  {g | ∃ w : List G, w.length ≤ r ∧ (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.prod = g}

/-- The least number of such factors with product `g`. It is `⊤` if `g` is outside the subgroup that `S` generates. -/
noncomputable def wordLength (S : Set G) (g : G) : ℕ∞ := ⨅ (r : ℕ) (_ : g ∈ wordBall S r), (r : ℕ∞)

/-- The diameter of the undirected Cayley graph. It is `⊤` if `S` does not generate the group. -/
noncomputable def diameter (S : Set G) : ℕ∞ := ⨆ g, wordLength S g

end Group
