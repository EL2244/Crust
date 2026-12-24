import Shared.Probability.Basic

/-!
# Nearly injective functions and their inverters (Definition 9.1)

A family `Φ` gives, for each index `s`, a partial function `Φ s` from points to values. Indices and points are uniform.
The paper also asks that the size of the domain be concentrated. The proofs here do not need this.
-/

noncomputable section
namespace MerklePuzzles

variable {S J V : Type} [Finite S] [Nonempty S] [Finite J] [Nonempty J] (Φ : S → J → Option V)

/-- The function is defined at each point with constant probability, and in expectation at most `β` other points have
the same value. -/
structure AlmostInjective (β : ℝ) : Prop where
  defined : ∀ x, 1 / 4 ≤ (unif S).pr fun s => Φ s x ≠ none
  collisions : ∀ x x', x ≠ x' → ((unif S).pr fun s => Φ s x ≠ none ∧ Φ s x = Φ s x') ≤ β / Nat.card J

/-- The probability that the function is defined at a random point, and that the inverter finds this point from its
value. -/
def recovery (inverter : S × V → Law J) : ℝ :=
  (unif S).ex fun s => (unif J).ex fun x => (Φ s x).elim 0 fun y => (inverter (s, y)).pr (· = x)

end MerklePuzzles
