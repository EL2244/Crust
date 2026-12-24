import SuperlinearShares.Definitions

/-!
# Selectors and the Latin square

Propositions 10.2 and 11.1 are about these coalitions. The main statements can be trusted without this file.
-/

namespace SuperlinearShares

open Finset

/-- The parties: `m` selectors `p a`, another `m` selectors `q b`, and the set `Y` of `N` parties `y j`. -/
abbrev Party (m N : ℕ) := Fin m ⊕ Fin m ⊕ Fin N

variable {m N : ℕ}

abbrev Party.p (a : Fin m) : Party m N := .inl a
abbrev Party.q (b : Fin m) : Party m N := .inr (.inl b)
abbrev Party.y (j : Fin N) : Party m N := .inr (.inr j)

open Party

/-- The selectors `Q + p_a - q_b`. They name the position `a + b`, which is taken modulo `m`. -/
def selectors (a b : Fin m) : Finset (Party m N) := insert (p a) ((univ.erase b).image q)

/-- The selectors `Q + p_a - q_b` together with a subset `Z` of `Y`. -/
def coalition (a b : Fin m) (Z : Finset (Fin N)) : Finset (Party m N) := Z.image y ∪ selectors a b

/-- The warm-up of Proposition 10.2. The position says which party of `Y` is needed. -/
def latinSquare (m : ℕ) : AccessStructure (Party m m) where
  Authorized A := ∃ a b, coalition a b {a + b} ⊆ A
  mono _ _ h := fun ⟨a, b, sub⟩ => ⟨a, b, sub.trans h⟩
  not_empty := by simp [coalition, selectors]

end SuperlinearShares
