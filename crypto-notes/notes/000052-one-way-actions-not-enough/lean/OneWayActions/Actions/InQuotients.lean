import OneWayActions.Towers.Basic

/-!
# What an action looks like through a hash

A group acts on the positions of a tower. Whether the encoded action is efficient, one-way, pseudorandom, or easy within a
subgroup is decided by the following four conditions. None of them mentions an oracle or a circuit.
-/

noncomputable section
namespace OneWayActions.Tower

variable {Ω : Type} (T : Tower Ω) (M : Type) [Group M] [MulAction M Ω]

/-- The action passes to every quotient. This makes it efficient. -/
def Invariant : Prop :=
  ∀ j ω (m : M) z z', (T.level j).hash ω z = (T.level j).hash ω z' →
    (T.level j).hash ω (m • z) = (T.level j).hash ω (m • z')

/-- At least `N` group elements keep any position of `start` within its class. This makes the action one-way. -/
def HasLargeClasses (start : Law Ω) (N : ℝ) : Prop :=
  ∀ j ≤ T.height, ∀ ω, ∀ z ∈ start.support, N ≤ Nat.card {m : M // (T.level j).hash ω (m • z) = (T.level j).hash ω z}

/-- Except with probability `ε`, two independent `t`-tuples of positions lie in one orbit of the quotient. This makes the
action pseudorandom on `t` samples. -/
def MergesOrbits (start : Law Ω) (t : ℕ) (ε : ℝ) : Prop :=
  ∀ j ≤ T.height, ((T.level j).keys.ex fun ω => ((start.iid (Fin t)).prod (start.iid (Fin t))).pr fun z =>
    ¬∃ m : M, ∀ i, (T.level j).hash ω (m • z.1 i) = (T.level j).hash ω (z.2 i)) ≤ ε

variable {M} in
/-- Usually, a member of `H` that takes `z` into the class of `z'` takes it to `z'` itself. This makes the action easy to
invert within `H`. It is the paper's condition (Universality) for `H`, with 1/4 in place of a tiny probability. -/
def Misses (H : Subgroup M) : Prop :=
  ∀ j, 0 < j → j ≤ T.height → ∀ z z', ((T.level j).keys.pr fun ω =>
    ∃ h ∈ H, (T.level j).hash ω (h • z) = (T.level j).hash ω z' ∧ h • z ≠ z') ≤ 1 / 4

end OneWayActions.Tower
