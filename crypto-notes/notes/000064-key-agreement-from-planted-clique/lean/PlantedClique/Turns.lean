import Shared.Probability.Definitions
import Shared.Complexity.Definitions.Bits

/-!
# Taking turns (Section 3.2)

In the protocols of Parts II and III the parties take turns at shortening their secret vectors. We count the turns down,
so that a secret with the number `t` has `n ^ t` entries. Here the messages `M t` and the secrets `X t` may be of any
types.
-/

noncomputable section

namespace PlantedClique

open Complexity

variable {M X : ℕ → Type}

/-- The messages of the last `t` turns, in the order in which they are sent. -/
def Turns (M : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | t + 1 => M t × Turns M t

instance Turns.bits [∀ t, Bits (M t)] : ∀ t, Bits (Turns M t)
  | 0 => (inferInstance : Bits Unit)
  | t + 1 => letI := Turns.bits t; (inferInstance : Bits (M t × Turns M t))

instance Turns.finite [∀ t, Finite (M t)] : ∀ t, Finite (Turns M t)
  | 0 => (inferInstance : Finite Unit)
  | t + 1 => letI := Turns.finite t; (inferInstance : Finite (M t × Turns M t))

/-- The state with `t` turns to go: the last message, the secret of the next speaker, and that of the listener. -/
abbrev State (M X : ℕ → Type) (t : ℕ) : Type := M t × X (t + 1) × X t

/-- In each turn the speaker reads the last message, sends a new one and obtains a new secret. Then the parties change
roles. The result is the messages and the last state. -/
def takeTurns (speak : ∀ t, M (t + 1) → X (t + 2) → Law (M t × X t)) :
    ∀ t, State M X t → Law (Turns M t × State M X 0)
  | 0, σ => .pure ((), σ)
  | t + 1, (B, x, y) =>
    (speak t B x).bind fun (Z, x') => (takeTurns speak t (Z, y, x')).map fun (later, last) => ((Z, later), last)

/-- The same equation without patterns, for rewriting. -/
theorem takeTurns_succ (speak : ∀ t, M (t + 1) → X (t + 2) → Law (M t × X t)) (t : ℕ) (σ : State M X (t + 1)) :
    takeTurns speak (t + 1) σ =
      (speak t σ.1 σ.2.1).bind fun s => (takeTurns speak t (s.1, σ.2.2, s.2)).map fun r => ((s.1, r.1), r.2) := rfl

end PlantedClique
