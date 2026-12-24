import SpnFromLpn.Keyed.Wires

/-!
# A Feistel network with many branches

The block consists of `ν` registers in a cycle. In each lap every register scrambles the next one, in some order. Other
gates come in between, and each of them acts within a single register.
-/

noncomputable section
namespace SpnFromLpn
open Complexity Cryptography Equiv

/-- The wires of a register, which holds `3 k` decks. -/
abbrev Register (k : ℕ) : Type := Fin (3 * k) × Fin 4

/-- A step of the network, whose registers have the wires `P`. -/
inductive Step (ν : ℕ) (P : Type)
  /-- The register `r` scrambles the register `r + 1`. -/
  | scramble (r : ZMod ν)
  /-- A gate acts within the register `r`. -/
  | padding (r : ZMod ν) (g : KeyedGate P)

variable {ν : ℕ} {P W : Type}

/-- The gates of a step, when the round function is `Φ`. -/
def Step.circuit (Φ : KeyedCircuit (P ⊕ P)) : Step ν P → KeyedCircuit (ZMod ν × P)
  | scramble r => relabel (Sum.elim (Prod.mk r) (Prod.mk (r + 1))) Φ
  | padding r g => [g.map (Prod.mk r)]

/-- The gates of the whole network. -/
def network (Φ : KeyedCircuit (P ⊕ P)) (steps : List (Step ν P)) : KeyedCircuit (ZMod ν × P) :=
  steps.flatMap (Step.circuit Φ)

/-- The steps make up `n` laps. -/
def IsLaps (n : ℕ) (steps : List (Step ν P)) : Prop :=
  ∃ laps : List (List (Step ν P)), steps = laps.flatten ∧ laps.length = n ∧ ∀ lap ∈ laps, ∀ r, .scramble r ∈ lap

/-- `StrongPRP`, for a cipher that is given by its law. -/
def IsStrong [Finite W] (μ : Law (Perm (W → F2))) (S : ℕ) (ε : ℝ) : Prop :=
  OracleIndist S ε (μ.map bothWays) (idealPermutation (W → F2))

end SpnFromLpn
