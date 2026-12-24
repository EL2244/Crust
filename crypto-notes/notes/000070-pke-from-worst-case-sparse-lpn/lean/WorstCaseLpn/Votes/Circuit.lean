import Shared.Algebra.Hamming
import Shared.Cryptography.Definitions.Attackers

/-! # Circuits of sums and nearly unanimous votes (Definition 6.1)

Sums are free, so the only gates are the votes. A sum of wires is given by its vector of coefficients. -/

namespace WorstCaseLpn
open Complexity Cryptography

/-- A wire is one of the inputs `I` or one of `B` gates. -/
abbrev Wire (I : Type) (B : ℕ) : Type := I ⊕ Fin B

/-- Every gate has one voter for each element of `K`, and a voter is a sum of wires. -/
abbrev VoteCircuit (I K : Type) (B : ℕ) : Type := Fin B → K → Wire I B → F2

variable {I K : Type} {B : ℕ}

/-- The voters of a gate read only inputs and earlier gates. -/
def Acyclic (C : VoteCircuit I K B) : Prop := ∀ g t g', g ≤ g' → C g t (.inr g') = 0

/-- When the wires have the values `val`, fewer than `r` voters dissent at each gate. -/
def Unanimous [Fintype I] [Fintype K] (r : ℕ) (C : VoteCircuit I K B) (val : Wire I B → F2) : Prop :=
  ∀ g, Finset.card {t | C g t ⬝ᵥ val ≠ val (.inr g)} < r

end WorstCaseLpn
