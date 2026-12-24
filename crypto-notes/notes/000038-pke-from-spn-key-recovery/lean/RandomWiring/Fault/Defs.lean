import RandomWiring.Definitions.RandomMatrix
import RandomWiring.Wiring.Controls

/-!
# What a gadget does

A gadget gives a fault with a switch (Proposition 11.5). The fault carries a formula `ψ`, the side wires carry its input
`p` and a guess `b` for the target, and the fault shows exactly when `ψ p = 1` and the guess is wrong.
-/

namespace RandomWiring
open Complexity Cryptography

variable {F : Type} [Words F] {a h μ : ℕ}

/-- A fault with a switch of `μ` bits. Only the words of `idle` and `side` at the side wires matter. -/
structure Fault (F : Type) (a h μ : ℕ) where
  /-- The difference in the round keys that carries a given formula. -/
  Δ : (Str μ → F2) → ℕ → State F a h
  /-- The values of the side wires for a guess and an input of the formula. -/
  side : F → Str μ → State F a h
  /-- Values of the side wires for which the fault has no effect. -/
  idle : State F a h

/-- The fault works for the round keys `κ` and the formulas of depth `e`, in a cipher of `r` rounds with a gadget that
reads the wires `U` at level `ℓ`. -/
structure Fault.Works (f : Fault F a h μ) (N : Network F a h) (r ℓ e : ℕ) (U : Bottom a h) (κ : ℕ → State F a h) :
    Prop where
  idle : ∀ x, (∀ v ∈ U.sides, N.encrypt κ ℓ x v = f.idle v) →
    ∀ ψ, HasDepth e ψ → N.encrypt (κ + f.Δ ψ) r x = N.encrypt κ r x
  shows : ∀ x b p, (∀ v ∈ U.sides, N.encrypt κ ℓ x v = f.side b p v) →
    ∃ Γ : State F a h, (Γ = 0 ↔ b = N.encrypt κ ℓ x U.target) ∧
      ∀ ψ, HasDepth e ψ → N.encrypt (κ + f.Δ ψ) r x = N.encrypt κ r x + if ψ p = 1 then Γ else 0

/-- A working fault between the levels `ℓ` and `ℓ + H` for all round keys. It changes only the round keys at these two
levels, and it depends only on a few key words strictly between them. -/
structure Faults (N : Network F a h) (r ℓ H μ e : ℕ) (U : Bottom a h) where
  fault : (ℕ → State F a h) → Fault F a h μ
  works : ∀ κ, (fault κ).Works N r ℓ e U κ
  Δ_eq_zero : ∀ κ ψ ℓ', ℓ' ≠ ℓ → ℓ' ≠ ℓ + H → (fault κ).Δ ψ ℓ' = 0
  /-- Each side wire depends on at most two bits of the input of the formula. -/
  two_bits : ∀ κ b v, ∃ i j, ∀ p p' : Str μ, p i = p' i → p j = p' j → (fault κ).side b p v = (fault κ).side b p' v
  /-- The levels and positions of the key words on which the fault depends. -/
  inner : Finset (ℕ × Position a h)
  inner_level : ∀ w ∈ inner, ℓ < w.1 ∧ w.1 < ℓ + H
  fault_congr : ∀ κ κ', (∀ w ∈ inner, κ w.1 w.2 = κ' w.1 w.2) → fault κ = fault κ'
  card_inner : inner.card ≤ a ^ (3 * H)
  card_wires : U.wires.card ≤ a ^ (3 * H)

end RandomWiring
