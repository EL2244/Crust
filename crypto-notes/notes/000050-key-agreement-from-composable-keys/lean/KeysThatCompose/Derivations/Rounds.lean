import KeysThatCompose.Derivations.Lines

/-!
# Inferences, rounds and derivations (Sections 7.2 and 8.1)

To pass from one line to the next, Bob sends Alice a random holding of the first. His request is real if its value is 1
and a dummy if its value is 0. Alice arranges his points in pairs, and commits to a bit under each pair by masking it
and exchanging its points if the bit is 1. An `Inference` says how this is done for one or two literals. A `Round` says
how inferences are wired together to make a whole line.
-/

noncomputable section
namespace KeysThatCompose.Derivations
open Complexity

variable {G X Slot V W M : Type} [Group G] [MulAction G X]

/-! ## Inferences -/

/-- How the parties infer a disjunction of literals, one for each slot, from two premises. -/
structure Inference (G X Slot : Type) where
  /-- 1 if the premises are joined by "or", so that their values add up, and 0 if they are joined by "and", so that
  their values are equal. -/
  either : F2
  slots : Finset Slot
  /-- The masks under which Alice commits. -/
  mask : Law G
  /-- The pair under which she commits in each slot, made from the points that hold the two premises. -/
  pair : (F2 → X) → (F2 → X) → Slot → F2 → X
  /-- The slot in which Bob finds each conclusion, given his mask on the first point of the second premise. -/
  slot : G → Slot → Slot
  /-- The key that he applies to the points in that slot, given the same mask. -/
  undo : G → G

/-- The inference leads from the premises `P` and `Q` to the conclusions `R`. In `dummy` and `real`, `u` is the value of
the second premise. -/
structure Inference.Valid (I : Inference G X Slot) (x : X) (P Q : Literal G) (R : Slot → Literal G) : Prop where
  mask : IsMask I.mask
  nonempty : I.slots.Nonempty
  permutes : ∀ h ∈ Q.mask.support, Set.BijOn (I.slot h) I.slots I.slots
  /-- If the premises together have value 0, then one of the commitments is hiding. -/
  dummy : ∀ u, (I.either = 0 → u = 0) → ∀ p q, P.HeldBy x p u → Q.HeldBy x q u →
    ∃ τ ∈ I.slots, Masked I.mask (I.pair p q τ 0) (I.pair p q τ 1)
  /-- If they have value 1, then Bob can turn the pairs, masked as they come back, into the sides of the conclusions. -/
  real : ∀ u, (I.either = 0 → u = 1) → ∀ p q, P.HeldBy x p (u + I.either) → Q.HeldBy x q u →
    ∀ h ∈ Q.mask.support, q 0 = h • Q.side u • x → ∀ τ ∈ I.slots, ∀ k ∈ I.mask.support, ∀ j,
      (R τ).HasType x (I.undo h • k • I.pair p q (I.slot h τ) j) (u + 1 + j)

/-! ## Rounds -/

/-- A round has gates `w : W`. Each gate applies an inference to two shares of the old line. It may also look at a short
linear summary of all the shares, with values in `M`, and on that basis switch itself off. This is how the logic splits
into cases. -/
structure Round (V W M G X Slot : Type) where
  inference : W → Inference G X Slot
  left : W → V
  right : W → V
  /-- The summary is the sum of the weights of the shares that are 1. -/
  weight : W → V → M
  test : W → M → F2
  /-- The gate and the slot from which each share of the new line comes. A share that has no source is 0. -/
  source : V → Option (W × Slot)

namespace Round
variable [Fintype V] [AddCommGroup M] [Module F2 M] (ρ : Round V W M G X Slot)

/-- The joint value of the two premises of a gate. -/
def control (w : W) (c : V → F2) : F2 := (ρ.inference w).either * c (ρ.left w) + c (ρ.right w)

def summary (w : W) (c : V → F2) : M := ∑ i, c i • ρ.weight w i

omit [Group G] [MulAction G X] [Fintype V] [AddCommGroup M] [Module F2 M] in
theorem control_add (w : W) (c z : V → F2) : ρ.control w (c + z) = ρ.control w c + ρ.control w z := by
  simp only [control, Pi.add_apply]
  ring

omit [Group G] [MulAction G X] in
theorem summary_add (w : W) (c z : V → F2) : ρ.summary w (c + z) = ρ.summary w c + ρ.summary w z := by
  simp only [summary, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- The value of a gate, which its conclusions share among them. -/
def value (w : W) (c : V → F2) : F2 := ρ.control w c * ρ.test w (ρ.summary w c)

/-- The round leads from the line `A` to the line `B`. -/
structure Valid (x : X) (A B : Line V G) : Prop where
  /-- Each gate makes a valid inference from the labels of its inputs to the labels of its outputs. -/
  infers : ∀ w, ∃ R, (ρ.inference w).Valid x (A.label (ρ.left w)) (A.label (ρ.right w)) R ∧
    ∀ o τ, ρ.source o = some (w, τ) → τ ∈ (ρ.inference w).slots ∧ B.label o = R τ
  /-- Premises that are joined by "and" always have equal shares. -/
  agree : ∀ w, (ρ.inference w).either = 0 → ∀ s c, (s, c) ∈ A.scheme → c (ρ.left w) = c (ρ.right w)
  /-- The gates turn a sharing of 1 into a sharing of 1, however each gate's value is divided among its slots. -/
  sound : ∀ c, (1, c) ∈ A.scheme → ∀ t : W → Slot → F2, (∀ w, ∑ τ ∈ (ρ.inference w).slots, t w τ = ρ.value w c) →
    ∃ c', (1, c') ∈ B.scheme ∧ ∀ o, (B.label o).Trivial ∨ c' o = (ρ.source o).elim 0 fun p => t p.1 p.2

end Round

/-! ## Derivations -/

/-- Lines, rounds from each line to the next, and a public way to read the value of the last line. Before a round, Bob
may `prepare` what he holds by non-interactive rules, so that the round starts from another `premise`. -/
structure Derivation (V W M G X Slot : Type) where
  line : ℕ → Line V G
  prepare : ℕ → Holding V X → Holding V X := fun _ held => held
  premise : ℕ → Line V G := line
  round : ℕ → Round V W M G X Slot
  read : Holding V X → F2

/-- Each of the first `m` rounds leads from its line to the next. -/
structure Derivation.Valid [Fintype V] [AddCommGroup M] [Module F2 M] (D : Derivation V W M G X Slot) (x : X) (m : ℕ) :
    Prop where
  masks : ∀ j ≤ m, ∀ i, IsMask ((D.line j).label i).mask
  prepare : ∀ j < m, (D.line j).Yields (D.premise j) x (D.prepare j)
  round : ∀ j < m, (D.round j).Valid x (D.premise j) (D.line (j + 1))

/-- The first line can carry either bit, while line `m` is visibly false: anyone can read its value. -/
structure Derivation.Reveals (D : Derivation V W M G X Slot) (x : X) (m : ℕ) : Prop where
  first : ∃ c, (1, c) ∈ (D.line 0).scheme
  read : ∀ held s, (D.line m).HeldBy x held s → D.read held = s

end KeysThatCompose.Derivations
