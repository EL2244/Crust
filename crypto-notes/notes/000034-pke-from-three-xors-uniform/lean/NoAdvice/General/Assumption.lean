import NoAdvice.Pads.Notions
import NoAdvice.PublicKeys.Setup

/-! # The three objects

The general theorem starts from pads, a weak pseudorandom function and a hard hint problem, each secure against
algorithms. Their sizes are those of Three XORs. The constant E comes from the trees, x and the depth D from the
function, and j and g fix the shape of the trees. -/

open scoped Classical

namespace NoAdvice
open Pke Unif

variable {α : Type} [HasInput α]

/-- The three objects at the scale z, for tables with 2^(Ej) z coordinates: an instantiation (Definition 8.1) that no
algorithm breaks. -/
structure ThreeObjects (E x j g D Y : ℕ) (e : α → Unif.Tree) (z : α → ℕ) : Prop where
  pads : HasSecurePads e (fun a => 2 ^ (E * j) * z a) (fun _ => g) fun a => 2 ^ j * z a
  function : HasFunction e (fun a => 2 ^ (E * j) * z a) (fun a => x * (j + 1) * z a) fun _ => D
  hint : HasHint e fun a => Y * z a

/-- Keys of 2^m bits cannot be guessed, and the three objects exist at all computed scales from m to C (m + 1). -/
def ThreeObjectsFrom (E x j g D C Y : ℕ) : Assumption := fun _ _ e m => (Negligible e fun a => 1 / 2 ^ 2 ^ m a) ∧
  ∀ z : _ → ℕ, (PTime e fun a => 2 ^ z a) → (∀ a, m a ≤ z a ∧ z a ≤ C * (m a + 1)) → ThreeObjects E x j g D Y e z

/-- For every x, all large j, and all g and D in range, there are C and Y such that the three objects give `Goal`. -/
def FromThreeObjects (E : ℕ) (Goal : Assumption → Prop) : Prop :=
  ∀ x, ∃ j₀, ∀ j ≥ j₀, ∀ g, 2 ≤ g → g ^ g ≤ 2 ^ j → ∀ D ≤ x * (j + 1),
    ∃ C Y, 0 < Y ∧ Goal (ThreeObjectsFrom E x j g D C Y)

theorem Negligible.longer_key {e : α → Unif.Tree} {m z : α → ℕ} (h : Negligible e fun a => 1 / 2 ^ 2 ^ m a)
    (le : ∀ a, m a ≤ z a) : Negligible e fun a => 1 / 2 ^ 2 ^ z a :=
  h.mono fun a =>
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (Nat.pow_le_pow_right two_pos (le a)))

end NoAdvice
