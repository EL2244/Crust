import Shared.Complexity.Definitions.Circuit
import Shared.Complexity.Definitions.Classes

/-!
# Circuit classes

These classes are non-uniform. The bounds are asked for only at all large lengths, so a language outside a class fails
its bound at infinitely many lengths.
-/

noncomputable section

namespace Complexity

open Filter

open Classical in
/-- The Boolean function that a language gives at the length `n`. -/
def atLength (L : Lang) (n : ℕ) : (Fin n → Bool) → Bool := fun x => decide (List.ofFn x ∈ L)

/-- The languages that agree with a language of `C` at infinitely many lengths. A language outside `io (SIZE s)` is hard
at all large lengths, which is possible only if it has content at every large length (`language A` has none at even lengths). -/
def io (C : Set Lang) : Set Lang := {L | ∃ L' ∈ C, ∃ᶠ n in atTop, atLength L n = atLength L' n}

/-- The languages with circuits of `s n` gates, each any function of two arguments. -/
def SIZE (s : ℕ → ℕ) : Set Lang := {L | ∀ᶠ n in atTop, InSize .binary (atLength L n) (s n)}

/-- `P/poly`. -/
def PPoly : Set Lang := {L | ∃ c : ℕ, L ∈ SIZE fun n => n ^ c}

/-- `NC^k`: polynomial size and depth `O(log^k n)`, with gates of two arguments. -/
def NC (k : ℕ) : Set Lang :=
  {L | ∃ c : ℕ, ∀ᶠ n in atTop, InSizeDepth .binary (atLength L n) (n ^ c) (c * Nat.log2 n ^ k)}

/-- `AC⁰`: polynomial size and constant depth, with AND and OR of any number of arguments. -/
def AC0 : Set Lang := {L | ∃ c d : ℕ, ∀ᶠ n in atTop, InSizeDepth .andOr (atLength L n) (n ^ c) d}

/-- `AC⁰[m]`: the same with gates that count modulo `m`. -/
def AC0Mod (m : ℕ) : Set Lang := {L | ∃ c d : ℕ, ∀ᶠ n in atTop, InSizeDepth (.andOrMod m) (atLength L n) (n ^ c) d}

/-- `TC⁰`: polynomial size and constant depth, with majority gates. -/
def TC0 : Set Lang := {L | ∃ c d : ℕ, ∀ᶠ n in atTop, InSizeDepth (.majority (n ^ c)) (atLength L n) (n ^ c) d}

end Complexity
