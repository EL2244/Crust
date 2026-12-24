import MerklePuzzles.Definitions.Problems
import Shared.LinearAlgebra.Definitions.Tensors

/-!
# Hard problems and one-way functions (Section 7)

The two models are those of the companion paper (note 000076), and so are all the problems but `findMaxCut`. `InSize A S` says that a
Boolean circuit with `S` gates and `S` coins carries out the randomized algorithm `A`. `InTime n A T` says that one
word-RAM program carries out `A N` in `T N` steps, with words of `O(log (n N))` bits. For exponential times we take
`n N = 2 ^ N`, and for polynomial times `n N = N`.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Filter

/-- The exponent of matrix multiplication over the rationals. -/
def ω : ℝ := Shared.matMulExponent ℚ

/-- The bound `2 ^ (γ N)`. -/
def exponential (γ : ℝ) (N : ℕ) : ℝ := 2 ^ (γ * N)

/-- The bound `n ^ c`. -/
def power (c : ℝ) (n : ℕ) : ℝ := n ^ c

/-! ## Worst-case hardness -/

/-- **Definition 7.1.** The four problems, with weights of `N ^ c₀` bits for any constant `c₀`. -/
def cutProblems : Set (ℕ → Problem) :=
  Set.range exactWeightCSP ∪ Set.range maxWeightCSP ∪ Set.range exactWeightCut ∪ Set.range maxCut

/-- Max-Cut as the introduction poses it. Where `maxCut` asks for the largest weight of a cut, this asks for any cut
that has that weight, as one bit for each vertex. -/
def findMaxCut (c₀ N : ℕ) : Problem where
  Input := Fin N → Fin N → Long c₀ N
  Output := BitString N
  correct w side := ∀ x, cutWeight c₀ N w x ≤ cutWeight c₀ N w fun u => if side u then 1 else 0

/-- Deterministic circuits of size `T` solve the problem at only finitely many lengths. -/
def HardForCircuits (P : ℕ → Problem) (T : ℕ → ℝ) : Prop := ∀ᶠ N in atTop, ¬ (P N).SolvedWithoutCoins (T N)

/-- The same for randomized circuits. This is the stronger notion, so we use it only in conclusions. -/
def HardForRandomCircuits (P : ℕ → Problem) (T : ℕ → ℝ) : Prop :=
  ∀ᶠ N in atTop, ∀ A, InSize A (T N) → ¬ (P N).SolvedBy A

/-- Every randomized program of time `T` solves the problem at only finitely many lengths. -/
def HardForPrograms (n : ℕ → ℕ) (P : ℕ → Problem) (T : ℕ → ℝ) : Prop :=
  ∀ A : ∀ N, (P N).Input → Law (P N).Output, InTime n A T → ∀ᶠ N in atTop, ¬ (P N).SolvedBy (A N)

/-! ## One-wayness -/

/-- The probability that `A` finds a preimage of `f x`, for uniform `x`. -/
def inversion {X Y : Type} [Finite X] [Nonempty X] (f : X → Y) (A : Y → Law X) : ℝ :=
  (unif X).ex fun x => (A (f x)).pr (f · = f x)

variable {X Y : ℕ → Type} [∀ N, Finite (X N)] [∀ N, Nonempty (X N)] [∀ N, Written (X N)] [∀ N, Written (Y N)]

/-- At all large lengths, randomized circuits of size `S` invert `f` with probability less than `1 / S`. -/
def OneWayForCircuits (f : ∀ N, X N → Y N) (S : ℕ → ℝ) : Prop :=
  ∀ᶠ N in atTop, ∀ A, InSize A (S N) → inversion (f N) A < 1 / S N

/-- Every randomized program of time `S` inverts `f` with probability less than `1 / S`, at all large lengths. -/
def OneWayForPrograms (n : ℕ → ℕ) (f : ∀ N, X N → Y N) (S : ℕ → ℝ) : Prop :=
  ∀ A : ∀ N, Y N → Law (X N), InTime n A S → ∀ᶠ N in atTop, inversion (f N) (A N) < 1 / S N

/-- For every program of time `S`, some program of time `T` solves the problem at every large length at which the first
one inverts `f` with probability at least `ε`. -/
def InvertersGiveSolvers (n : ℕ → ℕ) (f : ∀ N, X N → Y N) (S ε : ℕ → ℝ) (P : ℕ → Problem) (T : ℕ → ℝ) : Prop :=
  ∀ A : ∀ N, Y N → Law (X N), InTime n A S → ∃ solver : ∀ N, (P N).Input → Law (P N).Output, InTime n solver T ∧
    ∀ᶠ N in atTop, ε N ≤ inversion (f N) (A N) → (P N).SolvedBy (solver N)

end MaxCutOneWay
