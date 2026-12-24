import CollisionMemory.Statements

/-!
# Tests of the model

A lower bound is only as good as the class of algorithms that it covers. These statements show that the algorithms of the
textbooks are algorithms in our sense, with the same number of queries, the same space and the same law of the output.
-/

noncomputable section
namespace CollisionMemory
open Matrix Shared.Quantum

/-- Every algorithm in the usual model, with unitaries and the standard oracle, is an algorithm in ours. Its space is its
number of qubits. -/
def CoversUnitaries : Prop :=
  ∀ (X Y Out : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype Out]
    (A : QueryAlgorithm (X × Y) Out) (S : ℕ), Fintype.card ((X × Y) × A.Work) ≤ 2 ^ S →
    ∃ B : Algorithm X Y Out, B.Within A.queries S ∧ ∀ f E, B.prob f E = A.prob (standardOracle f) E

/-- So the main result holds in the usual model, with the same objects as in `TableAndSearch`. -/
def TradeoffForUnitaries : Prop :=
  ∀ p > (0 : ℝ), Tradeoff 1 fun N _ T S => ∃ (M : ℕ) (A : QueryAlgorithm (Fin M × Fin N) (Fin M × Fin M)),
    A.queries ≤ T ∧ Fintype.card ((Fin M × Fin N) × A.Work) ≤ 2 ^ S ∧
      p ≤ (unif (Fin M → Fin N)).ex fun f => A.prob (standardOracle f) (IsCollision f)

/-- A round of `w` standard queries on disjoint registers is one query to `(f ∘ ·)`, as in `ParallelTradeoff`. -/
def CoversParallel : Prop :=
  ∀ (X Y Out : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype Out] (w : ℕ)
    (A : QueryAlgorithm (Fin w → X × Y) Out) (S : ℕ), Fintype.card ((Fin w → X × Y) × A.Work) ≤ 2 ^ S →
    ∃ B : Algorithm (Fin w → X) (Fin w → Y) Out, B.Within A.queries S ∧
      ∀ (f : X → Y) E, B.prob (f ∘ ·) E = A.prob (parallel w (standardOracle f)) E

/-- The density matrix after `t` calls of the oracle `O`, each followed by a channel. -/
def runChannels {L : Type} [Fintype L] (ρ : Op L) (Φ : ℕ → Op L → Op L) (O : Op L) : ℕ → Op L
  | 0 => ρ
  | t + 1 => Φ t (O * runChannels ρ Φ O t * Oᴴ)

/-- The same holds for an algorithm that applies arbitrary channels to `S` qubits, so that it can measure and reuse them.
Its oracle may apply any unitary `U j (f j)` when the position register holds `j`. This includes the standard oracle, the
phase oracle, and forward and backward queries to a cipher with the key `j`. -/
def CoversChannels : Prop :=
  ∀ (X Y Work Out : Type) [Fintype X] [DecidableEq X] [Fintype Work] [DecidableEq Work] [Fintype Out] (T S : ℕ)
    (U : X → Y → Op Work) (ρ : Op (X × Work)) (Φ : ℕ → Op (X × Work) → Op (X × Work)) (effect : Out → Op (X × Work)),
    Fintype.card (X × Work) ≤ 2 ^ S → (∀ j y, IsUnitary (U j y)) → IsDensity ρ → (∀ t, IsChannel (Φ t)) → IsPOVM effect →
    ∃ B : Algorithm X Y Out, B.Within T S ∧
      ∀ f o, B.prob f (· = o) = expectation (effect o) (runChannels ρ Φ (controlled fun j => U j (f j)) T)

/-- Now each call is followed by an instrument, which prints some pairs. This is the part of the density matrix in which
the pairs printed so far are `o`. -/
def runPrinting {L Pair : Type} [Fintype L] [Fintype Pair] [DecidableEq Pair] (ρ : Op L)
    (Φ : ℕ → Finset Pair → Op L → Op L) (O : Op L) : ℕ → Finset Pair → Op L
  | 0, o => if o = ∅ then ρ else 0
  | t + 1, o => ∑ old, ∑ new, if old ∪ new = o then Φ t new (O * runPrinting ρ Φ O t old * Oᴴ) else 0

/-- An algorithm that prints pairs as it goes has write-only output. -/
def CoversPrinting : Prop :=
  ∀ (X Y Work : Type) [Fintype X] [DecidableEq X] [Fintype Work] [DecidableEq Work] (T S : ℕ)
    (U : X → Y → Op Work) (ρ : Op (X × Work)) (Φ : ℕ → Finset (X × X) → Op (X × Work) → Op (X × Work)),
    Fintype.card (X × Work) ≤ 2 ^ S → (∀ j y, IsUnitary (U j y)) → IsDensity ρ → (∀ t, IsInstrument (Φ t)) →
    ∃ B : Algorithm X Y (Finset (X × X)), B.Within T S ∧ B.WriteOnly ∧
      ∀ f o, B.prob f (· = o) = (runPrinting ρ Φ (controlled fun j => U j (f j)) T o).trace.re

end CollisionMemory
