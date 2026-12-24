import RandomWiring.Network.Paths

/-!
# What the attacker needs from the wiring

The lower gadget lies before full diffusion and the upper gadget after it. The attacker has to hold the side wires of
each at prescribed values while it varies the target. This file says which paths make that possible (Definitions 12.1
and 12.2). It sees of a gadget only the wires that enter it.
-/

namespace RandomWiring

/-- The wires that enter a gadget from below. One is the *target*, and the others are the *side wires*. -/
structure Bottom (a h : ℕ) where
  wires : Finset (Position a h)
  target : Position a h
  target_mem : target ∈ wires

/-- The side wires. -/
def Bottom.sides {a h : ℕ} (U : Bottom a h) : Finset (Position a h) := U.wires.erase U.target

/-- The lower gadget takes the `H₁` rounds after level `ℓ₁`, and the upper one the `H₂` rounds after level `ℓ₂`. Two
differences that are injected at level `L` meet at level `J` on their way to the upper target. -/
structure Windows where
  (ℓ₁ H₁ ℓ₂ H₂ J : ℕ)

/-- The level at which differences are injected. -/
def Windows.L (P : Windows) : ℕ := 8 * P.H₂

/-- The inequalities (12.1) and the bounds on `J`, where `D` is the number of rounds for full diffusion. -/
structure Windows.Fit (P : Windows) (D : ℝ) : Prop where
  lower : 7 * P.H₁ ≤ D - P.ℓ₁ ∧ D - P.ℓ₁ ≤ 8 * P.H₁
  upper : √D ≤ P.ℓ₂ - D ∧ P.ℓ₂ - D ≤ P.H₂
  heights : 10 * P.H₂ ≤ P.H₁ ∧ P.H₁ ≤ D / 30
  meeting : 10 * P.H₁ ≤ P.J ∧ P.J ≤ D / 2

namespace Wiring
variable {a h : ℕ} (W : Wiring a h) (P : Windows) (U₁ U₂ : Bottom a h)

/-- The node of column `y` in round `L` is below the lower target, and all plaintext words below it are controls of that
target. The paper calls such nodes *observable* in every round, but we need only round `L`. -/
def Observable (y : Fin h) : Prop :=
  ∃ i, W.Below (P.ℓ₁ - P.L) (y, i) U₁.target ∧ ∀ u, W.Below P.L u (y, i) → W.IsControl P.ℓ₁ U₁.wires u U₁.target

/-- An *injection wire* is a control of the upper target at level `L` that is written by an observable node. -/
def IsInjection (v : Position a h) : Prop := W.IsControl (P.ℓ₂ - P.L) U₂.wires v U₂.target ∧ W.Observable P U₁ v.1

/-- A wire at level `J` is *accessible* if it is below the upper target, and each wire two levels below it is above an
injection wire. -/
def Accessible (w : Position a h) : Prop :=
  W.Below (P.ℓ₂ - P.J) w U₂.target ∧ ∀ i j, ∃ v, W.IsInjection P U₁ U₂ v ∧ W.Below (P.J - 2 - P.L) v (W.down w [i, j])

/-- Exactly one path leads from the node of column `y` in round 1 to some accessible wire. -/
def Covered (y : Fin h) : Prop :=
  ∃ w, W.Accessible P U₁ U₂ w ∧ ∃! ω : List (Fin a), ω.length = P.J - 1 ∧ (W.down w ω).1 = y

/-- The three properties of the gadgets in a good wiring. -/
structure HasControls : Prop where
  /-- Each lower side wire has a control in the plaintext. -/
  lower : ∀ v ∈ U₁.sides, ∃ u, W.IsControl P.ℓ₁ U₁.wires u v
  /-- Each upper side wire has a control at level `L` that can be set without disturbing the lower gadget. -/
  upper : ∀ v ∈ U₂.sides, ∃ u, W.IsControl (P.ℓ₂ - P.L) U₂.wires u v ∧
    ∀ x, W.Below P.L x u → ∀ v' ∈ U₁.wires, ¬W.Below P.ℓ₁ x v'
  /-- Almost every node of the first round has exactly one path to some accessible wire. -/
  covered : ∃ exceptions : Finset (Fin h), exceptions.card ≤ a ^ (P.J + 5 * P.H₁) ∧
    ∀ y, y ∉ exceptions → W.Covered P U₁ U₂ y

end Wiring
end RandomWiring
