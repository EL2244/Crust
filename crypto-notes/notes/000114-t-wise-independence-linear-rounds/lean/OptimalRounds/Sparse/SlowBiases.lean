import OptimalRounds.General.Transition
import OptimalRounds.Sparse.Round

/-!
# What a slow bias looks like

Three rounds leave only functions that are already mixed on all but a few words. Such a function can record two things:
the values of those few words, and which states agree on all the others. This file has the vocabulary for saying so.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset AESIndependence

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] {b t : ℕ}

/-- No two states of the tuple agree on all the words in `K`. -/
def DistinctOn (K : Finset Pos) (x : Fin t → State Pos b) : Prop := ∀ j j', (∀ i ∈ K, x j i = x j' i) → j = j'

/-- On the tuples whose states are distinct on `K`, the function `v` depends only on the words outside `K`. -/
def Forgets (K : Finset Pos) (v : TupleSpace (State Pos b) t) : Prop :=
  ∀ x y, DistinctOn K x → DistinctOn K y → (∀ j, ∀ i ∉ K, x j i = y j i) → v x = v y

/-- `v` forgets all but at most `d` words. -/
def Slow (d : ℕ) (v : TupleSpace (State Pos b) t) : Prop := ∃ K : Finset Pos, #Kᶜ ≤ d ∧ Forgets K v

/-- Up to a remainder of length at most `ε`, `v` is a sum of `good` vectors whose lengths add up to at most `A`. -/
def Decomposes {E : Type} [NormedAddCommGroup E] (good : E → Prop) (A ε : ℝ) (v : E) : Prop :=
  ∃ terms : List E, (∀ u ∈ terms, good u) ∧ (terms.map (‖·‖)).sum ≤ A ∧ ‖v - terms.sum‖ ≤ ε

/-- Three rounds `R` take every function on `t`-tuples nearly to a sum of functions that forget all but `d` words. -/
def ThreeRoundsLeaveSlow (R : Perm (State Pos b)) (t d : ℕ) (A ε : ℝ) : Prop :=
  ∀ f, Decomposes (Slow d) (A * ‖f‖) (ε * ‖f‖) (cipherOp t R 3 f)

end OptimalRounds.Sparse
