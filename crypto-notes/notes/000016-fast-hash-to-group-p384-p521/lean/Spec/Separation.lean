import Spec.Game

/-!
# One oracle for several purposes

Definitions only.
-/
namespace HashToGroup.Game

/-- The answers of two oracles. -/
abbrev Both {Q Q' : Type} (A : Q → Type) (A' : Q' → Type) : Q ⊕ Q' → Type
  | .inl q => A q
  | .inr q => A' q

/-- Two independent oracles: each answers from its own state and leaves that of the other alone. -/
noncomputable def beside {Q Q' σ σ' : Type} {A : Q → Type} {A' : Q' → Type} (O : Oracle Q A σ)
    (O' : Oracle Q' A' σ') : Oracle (Q ⊕ Q') (Both A A') (σ × σ')
  | .inl q, (s, s') => (O q s).map fun r => (r.1, r.2, s')
  | .inr q, (s, s') => (O' q s').map fun r => (r.1, s, r.2)

variable {M M' W X Y : Type} [DecidableEq W] [Fintype X] [Nonempty X]

/-- One random oracle h on W serves the construction on inputs e m, and anything else on inputs e' m'. -/
noncomputable def sharedWorld (f : X → Y) (e : M → W) (e' : M' → W) :
    Oracle ((M ⊕ M) ⊕ M') (Both (Answer M X Y) fun _ => X) (W → Option X)
  | .inl (.inl m), T => randomOracle (e m) T
  | .inl (.inr m), T => (randomOracle (e m) T).map fun r => (f r.1, r.2)
  | .inr m', T => randomOracle (e' m') T

end HashToGroup.Game
