import Mathlib
import ThreeXors.Pads.Splitting.SumsOfBlindProducts
import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Bridge.Circuit
import Foundations.Prob.Plant

/-! An avoider of a set (`Avoider`) is a circuit that rejects its members but accepts a given fraction of all
strings. `FormsN` says that, for any t disjoint windows, a table is a sum of R products with one factor blind to
each window. The minimax and amplification steps are stated. -/

open scoped Classical

noncomputable section
namespace Pke.Natural
open Pke.Keys Pke.BiasedNoise.Node

/-- Forms consisting of `R` terms. -/
def FormsN {X : Type} (T : Table X) (t R : ℕ) : Prop :=
  ∀ D : Fin t → Finset X, Pairwise (Function.onFun Disjoint D) → ProdSum D R T

/-- A circuit of size `Z` accepting at least a fraction `α` of all strings and rejecting every member of `G`. -/
def Avoider {Y : Type} [Finite Y] (G : Set (Y → F2)) (Z : ℕ) (α : ℝ) : Prop :=
  ∃ A : (Y → F2) → F2, HasCirc A Z ∧ α ≤ (unif (Y → F2)).pr (fun T => A T = 1) ∧ ∀ T ∈ G, A T = 0

/-- Minimax: if `G` has no avoider, then some multiset of elements of `G` is pseudorandom. -/
def MinimaxStatement : Prop := ∃ c, ∀ {Y : Type} [Fintype Y] (G : Set (Y → F2)) (S : ℕ), 0 < S →
  ¬Avoider G ((S + Fintype.card Y + 2) ^ c) (1 / (4 * S)) →
    ∃ (K : Type) (_ : Finite K) (_ : Nonempty K) (F : K → Y → F2), (∀ k, F k ∈ G) ∧ Pseudorandom S (1 / S) F

/-- Largeness can be raised to one half, at the cost of a few additional terms. -/
def AmplifyStatement : Prop := ∃ c, ∀ (n t R Z j : ℕ), 2 ≤ t →
  Avoider {T : Table (Fin n) | FormsN T t (R + c * j * (n + 1) ^ 2)} Z (1 / 2 ^ j) →
    Avoider {T : Table (Fin n) | FormsN T t R} (2 ^ (c * j) * (Z + 2 ^ n + 1)) (1 / 2)

end Pke.Natural
