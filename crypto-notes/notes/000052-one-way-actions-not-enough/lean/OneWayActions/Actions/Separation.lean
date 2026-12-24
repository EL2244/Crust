import OneWayActions.Statements
import OneWayActions.Actions.OneWay
import OneWayActions.Actions.Pseudorandom
import OneWayActions.OneOracle.Eavesdropper

/-!
# One oracle for an action

This puts together a variant of Theorem 6.3, for the towers of `Towers/Basic`. Its other parts, which are claims about almost
all worlds, are the hardness of games (`OneOracle/Games`, applied in `OneWay` and `Pseudorandom`) and the transporter algorithm
(`Transporter`).
-/

namespace OneWayActions
open Complexity Filter

variable {Ω M G : ℕ → Type} [∀ n, Finite (Ω n)] {T : Towers Ω} [∀ n, Group (M n)] [∀ n, MulAction (M n) (Ω n)]
  [∀ n, Group (G n)] [∀ n, Coded (G n)] [∀ n, Bits (G n)] [∀ n, Finite (G n)]

/-- **An oracle from a tower** (a variant of Theorem 6.3). In almost all worlds the oracle computes a given function, makes the
action efficient and breaks every protocol. So it does all this together with anything else that holds in almost all worlds. -/
theorem Blueprints.separation (B : Blueprints T M G) {claim : Oracle → (∀ n, Action (G n)) → Prop}
    (holds : ∀ᶠ w in T.hashing.worlds, claim w.oracle (B.action w)) : Statements.Separation G claim := fun given => by
  obtain ⟨w, all⟩ := ((Hashing.eventually_computes_fixed given (.const Bool)).and <| B.eventually_efficient.and <|
    (Hashing.eventually_breaks T.predictable).and holds).exists
  exact ⟨w.oracle, B.action w, all⟩

end OneWayActions
