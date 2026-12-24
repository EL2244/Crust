import Mathlib
import Shared.Algebra.Codes.Defs
import Shared.Algebra.Graphs.MultigraphDefs
import Shared.Cryptography.Definitions.Algorithms
import Shared.Cryptography.Definitions.NoisyEquations
import Shared.LinearAlgebra.Definitions.Growth

/-!
# Definitions

Systems of parities, their dual distance and expansion, and what it means for a family of systems to be easy.
`F2` is the field with two elements, `Str M` is `Fin M → F2`, and `hammingNorm` counts nonzero coordinates.
-/

noncomputable section
namespace DualDistance
open Complexity Cryptography Finset Matrix Shared

/-! ## One system -/

/-- A system of `M` equations in `N` variables. -/
structure System where
  M : ℕ
  N : ℕ
  A : Matrix (Fin M) (Fin N) F2

/-- A Turing machine writes a system down as its two dimensions and the table of its entries. -/
instance : Coded System :=
  .comap (fun S => (⟨S.M, S.N, S.A⟩ : Σ M N, Matrix (Fin M) (Fin N) F2)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

namespace System
variable (S : System)

/-- The variables of an equation. -/
def vars (e : Fin S.M) : Finset (Fin S.N) := {x | S.A e x = 1}

/-- The *star* of a variable is the set of equations that contain it. -/
def star (x : Fin S.N) : Finset (Fin S.M) := {e | S.A e x = 1}

/-- Every equation has exactly `k` variables. -/
def HasArity (k : ℕ) : Prop := ∀ e, #(S.vars e) = k

/-- Every set of at most `D` rows is linearly independent. -/
def DualDistanceAtLeast (D : ℝ) : Prop := ∀ T : Finset (Fin S.M), #T ≤ D → LinearIndepOn F2 S.A.row T

/-- Any `j ≤ D` equations together contain at least `α j` variables. -/
def Expanding (D α : ℝ) : Prop := Bipartite.IsExpander S.vars D α

/-- The noisy XOR problem on this system: the secret `s` is uniform, and each bit of `A s` is flipped with
probability `η`. -/
def noisy (η : ℝ) : NoisyEquations F2 (Fin S.M) (Fin S.N) where
  matrix := Law.pure S.A
  secret := unif (Str S.N)
  error := bernoulliBits (Fin S.M) η

end System

/-! ## Families of systems -/

variable (S : ℕ → System)

/-- An infinite family of systems with `k` variables in each equation and `N ≤ M = O(N)`. We ask for more than the
paper's theorems do: each variable is in a bounded number of equations, and the sizes have only polynomial gaps. -/
structure Sparse (k : ℕ) : Prop where
  arity : ∀ n, (S n).HasArity k
  linear_size : ∃ C, ∀ n, (S n).N ≤ (S n).M ∧ (S n).M ≤ C * (S n).N
  bounded_stars : ∃ Δ, ∀ n x, #((S n).star x) ≤ Δ
  grows : ∀ n, n ≤ (S n).M
  polyBounded : PolyBounded fun n => (S n).M

/-- The dual distance is `N ^ Ω(1)`. -/
def PolynomialDualDistance : Prop := ∃ c > (0 : ℝ), ∀ n, (S n).DualDistanceAtLeast (((S n).N : ℝ) ^ c)

/-- The dual distance is `Ω(N)`. -/
def LinearDualDistance : Prop := ∃ δ > (0 : ℝ), ∀ n, (S n).DualDistanceAtLeast (δ * (S n).N)

/-- The systems are `(N ^ Ω(1), α)`-expanding. -/
def PolynomiallyExpanding (α : ℝ) : Prop := ∃ c > (0 : ℝ), ∀ n, (S n).Expanding (((S n).N : ℝ) ^ c) α

/-- The systems are `(Ω(N), α)`-expanding. -/
def LinearlyExpanding (α : ℝ) : Prop := ∃ δ > (0 : ℝ), ∀ n, (S n).Expanding (δ * (S n).N) α

/-! ## Easy families -/

/-- The tests accept every `A s` with at most `η M` bits flipped, but only a fraction `2 ^ (-Ω(M))` of all vectors. -/
structure Separates (η : ℝ) (accepts : ∀ n, Str (S n).M → Prop) : Prop where
  complete : ∀ n s flips, hammingNorm flips ≤ η * (S n).M → accepts n ((S n).A *ᵥ s + flips)
  sound : ∃ δ > (0 : ℝ), ∀ n, (unif (Str (S n).M)).pr (accepts n) ≤ (2 : ℝ) ^ (-δ * (S n).M)

/-- The family is **easy at noise rate `η`**: circuits of size polynomial in `M` separate. -/
def Easy (η : ℝ) : Prop :=
  ∃ (test : ∀ n, Str (S n).M → Bool) (size : ℕ → ℕ),
    PolyBounded size ∧ (∀ n, HasCirc (test n) (size (S n).M)) ∧ Separates S η fun n y => test n y

/-- One Turing machine separates in polynomial time, given only `n` and the vector. -/
def UniformlyEasy (η : ℝ) : Prop :=
  ∃ test : ∀ n, Str (S n).M → Bool, Efficient test ∧ Separates S η fun n y => test n y

/-- The *syndrome matrix* `∑ yₑ uₑ vₑᵀ` of the word `y`, where each equation `e` has been given vectors `uₑ` and
`vₑ`. -/
def syndrome {E ι κ F : Type} [Fintype E] [Field F] (u : E → ι → F) (v : E → κ → F) (y : E → F2) : Matrix ι κ F :=
  ∑ e with y e = 1, vecMulVec (u e) (v e)

/-- One rank computation separates. Over a fixed finite field, the matrices `uₑ vₑᵀ` sum to zero on every star, and the
test accepts if the syndrome matrix has rank at most `η M`. -/
def EasyByRank (η : ℝ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (u v : ∀ n, Fin (S n).M → Fin (S n).M → F),
    (∀ n x, ∑ e ∈ (S n).star x, vecMulVec (u n e) (v n e) = 0) ∧
    Separates S η fun n y => (syndrome (u n) (v n) y).rank ≤ η * (S n).M

/-! ## Hard families -/

/-- A very weak sense in which noisy XOR might be hard: whatever the polynomial bound on their size, circuits fail on
infinitely many of the systems to have advantage above some constant `ε < 1`. -/
def WeaklyHard (η : ℝ) : Prop :=
  ∀ size : ℕ → ℕ, PolyBounded size →
    ∃ ε < (1 : ℝ), ∃ᶠ n in Filter.atTop, ((S n).noisy η).DecisionHard (size (S n).M) ε

/-- Hardness that is exponential in `D`: for some `c > 0` and all large `n`, circuits of size `T = exp (c D)` have
advantage at most `1 / T`. -/
def ExponentiallyHard (η : ℝ) (D : ℕ → ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n in Filter.atTop, ((S n).noisy η).DecisionHard ⌊Real.exp (c * D n)⌋₊ (1 / Real.exp (c * D n))

/-- Circuits of polynomial size have negligible advantage in telling the noise rate `η` from the rate `η + 1/M`. -/
def NearbyRatesHard (η : ℝ) : Prop :=
  Indistinguishable (fun n => ((S n).noisy η).sample) fun n => ((S n).noisy (η + 1 / (S n).M)).sample

/-! ## Spaces of multipliers -/

/-- The dimension of the restriction of a space of functions to the set `T`. -/
def dimOn {E F : Type} [Field F] (B : LinearCode F E) (T : Finset E) : ℕ := (B.restrict ((↑) : T → E)).dim

end DualDistance
