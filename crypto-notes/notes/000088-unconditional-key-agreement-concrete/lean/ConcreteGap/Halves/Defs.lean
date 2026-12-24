import Mathlib
import Shared.Complexity.Definitions.Bits

/-!
# Halves that take turns

This is all that the rest of the proof knows about a small circuit. The circuit reads a first seed and a string `t`. It is
cut into two halves, and its gates are divided into `K` intervals. In each interval one half works and the other waits.
The waiting half sees the seed, the bits of `t` outside a set `I j`, and a short *gift* from which it can play out the
interval alone. The point is that the changes of `t` that escape it in one interval are already determined by what the
other half saw in the interval before. Intervals are numbered from 0.
-/

namespace ConcreteGap
open Complexity

variable {Seed T : Type}

/-- The waiting half does not notice that `d` is added to `t`: the change lies within `I`, and leaves the gift as it is. -/
def Unnoticed (I : Finset T) (gift : (T → F2) → ℕ) (t d : T → F2) : Prop :=
  (∀ i ∉ I, d i = 0) ∧ gift (t + d) = gift t

/-- `A` is computed in `K` turns. In turn `j` the bits in `I j` are hidden but for a gift of `g j` bits. -/
structure TakesTurns (K : ℕ) (I : ℕ → Finset T) (g : ℕ → ℝ) (gift : ℕ → Seed → (T → F2) → ℕ)
    (A : Seed → (T → F2) → F2) : Prop where
  /-- The gift takes at most `2 ^ g j` values. -/
  short : ∀ j < K, ∀ σ t, (gift j σ t + 1 : ℝ) ≤ 2 ^ g j
  /-- What is hidden in the first turn does not depend on the seed. -/
  first : ∀ σ σ' t d, Unnoticed (I 0) (gift 0 σ) t d → Unnoticed (I 0) (gift 0 σ') t d
  /-- What is hidden in the next turn does not depend on what is hidden in this one. -/
  rectangle : ∀ j, j + 1 < K → ∀ σ t e d, Unnoticed (I j) (gift j σ) t e →
    Unnoticed (I (j + 1)) (gift (j + 1) σ) t d → Unnoticed (I (j + 1)) (gift (j + 1) σ) (t + e) d
  /-- The answer does not depend on what is hidden in the last turn. -/
  answer : ∀ σ t d, Unnoticed (I (K - 1)) (gift (K - 1) σ) t d → A σ (t + d) = A σ t

/-- Every circuit with at most `S` gates takes `K` turns, if it reads a seed of `ℓ` bits, a string of `q` bits and any
number of further bits `p`. In turn `j` at least `E j` bits stay hidden, even after a fraction `δ j` of `I j` is given away.
The sets `I j` and the lengths of the gifts do not depend on `p`. -/
def SmallCircuitsTakeTurns (S ℓ q K : ℕ) (δ E : ℕ → ℝ) : Prop :=
  ∀ (B T P : Type) [Fintype B] [Fintype T] [Fintype P], Fintype.card B = ℓ → Fintype.card T = q →
    ∀ A : (B → F2) × (T → F2) × (P → F2) → F2, HasCirc A S →
      ∃ (I : ℕ → Finset T) (g : ℕ → ℝ), (∀ j < K, E j ≤ (1 - δ j) * (I j).card - g j) ∧
        ∀ p, ∃ gift, TakesTurns K I g gift fun σ t => A (σ, t, p)

end ConcreteGap
