import DualDistance.Definitions

/-!
# Neither dual distance nor expansion makes noisy 3-XOR hard

The statements of the paper. Importing `DualDistance.Main` gives the proofs of all of them.
-/

namespace DualDistance
open Complexity Cryptography Finset Matrix Shared

/-! ## Many useless checks make one good test -/

/-- If the matrices `uₑ vₑᵀ` sum to zero on every star, then **the rank of the syndrome matrix is at most the number of
flips**, whatever the secret. -/
def RankAtMostFlips : Prop :=
  ∀ (S : System) (F : Type) [Field F] [CharP F 2] (a b : ℕ) (u : Fin S.M → Fin a → F) (v : Fin S.M → Fin b → F),
    (∀ x, ∑ e ∈ S.star x, vecMulVec (u e) (v e) = 0) →
    ∀ s flips, (syndrome u v (S.A *ᵥ s + flips)).rank ≤ hammingNorm flips

/-! ## The two counterexamples -/

/-- **Theorem 1.1.** For every `η < 3/16`, there is an explicit family of systems with `k = 3`, `M = O(N)` and dual
distance `N ^ Ω(1)` that is easy at noise rate `η`. *Explicit* means that a Turing machine writes down the `n`th system
in time polynomial in `n`.

The last line adds what Section 5 says of the same family: a rank test succeeds, so does a test without advice, there
are more equations than variables, and the systems expand by every factor below 2 (Remark 5.3). -/
def EasyWithLargeDualDistance : Prop :=
  ∀ η < (3 / 16 : ℝ), ∃ S : ℕ → System,
    PolyTime S ∧ Sparse S 3 ∧ PolynomialDualDistance S ∧ Easy S η ∧
    EasyByRank S η ∧ UniformlyEasy S η ∧ (∀ n, (S n).N < (S n).M) ∧ ∀ α < 2, PolynomiallyExpanding S α

/-- **Theorem 1.2.** For all `k ≥ 3`, `α < k - 1` and `C`, there is a family of `(Ω(N), α)`-expanding systems with
`C N ≤ M = O(N)` that is easy at some constant noise rate. Again the test is one rank computation. -/
def EasyOnExpanders : Prop :=
  ∀ (k C : ℕ) (α : ℝ), 3 ≤ k → α < k - 1 → ∃ S : ℕ → System,
    Sparse S k ∧ LinearlyExpanding S α ∧ (∀ n, C * (S n).N ≤ (S n).M) ∧ ∃ η > 0, Easy S η ∧ EasyByRank S η

/-! ## The conjectures are false -/

/-- If a family is easy at rate `η`, then at any smaller constant rate, circuits of polynomial size solve the noisy XOR
problem with advantage more than `1 - 2 ^ (-Ω(M))`. -/
def EasyImpliesBroken : Prop :=
  ∀ (S : ℕ → System) (η η' : ℝ), Easy S η → 0 ≤ η' → η' < η →
    ∃ size : ℕ → ℕ, PolyBounded size ∧ ∃ δ > (0 : ℝ), ∃ M₀, ∀ n, M₀ ≤ (S n).M →
      ¬ ((S n).noisy η').DecisionHard (size (S n).M) (1 - (2 : ℝ) ^ (-δ * (S n).M))

/-- **Dual distance does not make noisy 3-XOR hard,** at any noise rate below `3/16`. -/
def DualDistanceIsNotEnough : Prop :=
  ∀ η : ℝ, 0 ≤ η → η < 3 / 16 → ¬ ∀ S, Sparse S 3 → PolynomialDualDistance S → WeaklyHard S η

/-- Nor does expansion by a factor close to 2, on sets of `N ^ Ω(1)` equations. -/
def PolynomialExpansionIsNotEnough : Prop :=
  ∀ η α : ℝ, 0 ≤ η → η < 3 / 16 → α < 2 →
    ¬ ∀ S, Sparse S 3 → PolynomiallyExpanding S α → (∀ n, (S n).N < (S n).M) → WeaklyHard S η

/-- Assumption 6 of Applebaum, Damgård, Ishai, Nielsen and Zichron (ePrint 2017/617) says that noisy linear equations
with a sparse matrix are exponentially hard in its dual distance. It fails over `F2` for `k = 3`, even if the constant
in the exponent may depend on the family. -/
def NotExponentialInDualDistance : Prop :=
  ∀ η : ℝ, 0 ≤ η → η < 3 / 16 → ¬ ∀ (S : ℕ → System) (D : ℕ → ℝ), Sparse S 3 →
    Filter.Tendsto D Filter.atTop Filter.atTop → (∀ n, (S n).DualDistanceAtLeast (D n)) → ExponentiallyHard S η D

/-- **Expansion does not make noisy `k`-XOR hard,** at any noise rate below some positive constant, whatever ratio of
equations to variables is asked for. For `k ≥ 5` this includes the factor `α = 3k/4`. -/
def ExpansionIsNotEnough : Prop :=
  ∀ (k C : ℕ) (α : ℝ), 3 ≤ k → α < k - 1 → ∃ η₀ > 0, ∀ η : ℝ, 0 ≤ η → η < η₀ →
    ¬ ∀ S, Sparse S k → LinearlyExpanding S α → (∀ n, C * (S n).N ≤ (S n).M) → WeaklyHard S η

/-- Assumption 22 of Ishai, Kushilevitz, Li, Ostrovsky, Prabhakaran, Sahai and Zuckerman (ECCC TR13-143) says that an
expander hides the difference between nearby noise rates. For `k ≥ 5`, it cannot hold for all systems of the kind that
they use, which have `α = 3k/4` and `N < M = O(N)`. -/
def ExpansionDoesNotHideTheRate : Prop :=
  ∀ (k C : ℕ) (α : ℝ), 3 ≤ k → α < k - 1 → ∃ η₀ > 0, ∀ η : ℝ, 0 ≤ η → η < η₀ →
    ¬ ∀ S, Sparse S k → LinearlyExpanding S α → (∀ n, C * (S n).N ≤ (S n).M) → NearbyRatesHard S η

/-- At such rates, even dual distance `Ω(N)` does not make noisy 3-XOR hard. -/
def LinearDualDistanceIsNotEnough : Prop :=
  ∃ η₀ > 0, ∀ η : ℝ, 0 ≤ η → η < η₀ → ¬ ∀ S, Sparse S 3 → LinearDualDistance S → WeaklyHard S η

/-! ## The range of the expansion factor -/

/-- Expansion by a factor above `k/2` gives dual distance. -/
def ExpansionGivesDualDistance : Prop :=
  ∀ (S : System) (k : ℕ) (D α : ℝ), S.HasArity k → k / 2 < α → S.Expanding D α → S.DualDistanceAtLeast D

/-- The factor in Theorem 1.2 is close to optimal: on sets of up to `D` equations, no system with `M ≥ N` expands by
more than `k - 1 + 1/D`. -/
def ExpansionIsNearlyOptimal : Prop :=
  ∀ (S : System) (k D : ℕ) (α : ℝ), S.HasArity k → 2 ≤ k → 0 < S.N → S.N ≤ S.M → 0 < D →
    S.Expanding D α → α ≤ k - 1 + 1 / D

/-! ## For use in other papers -/

/-- **Proposition 6.4.** There are expanders with a space of functions on the equations whose restrictions to the stars
have dimensions that sum to at most `ρ M`, and whose restriction to any `j` equations has dimension `Ω(j)`. -/
def ExpandersWithMultipliers : Prop :=
  ∀ (k : ℕ) (α ρ : ℝ), 3 ≤ k → α < k - 1 → 0 < ρ →
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (S : ℕ → System) (B : ∀ n, LinearCode F (Fin (S n).M)),
      Sparse S k ∧ LinearlyExpanding S α ∧ (∀ n, (S n).N ≤ ρ * (S n).M) ∧
      (∀ n, ∑ x, (dimOn (B n) ((S n).star x) : ℝ) ≤ ρ * (S n).M) ∧
      ∃ γ > (0 : ℝ), ∀ n T, γ * #T ≤ dimOn (B n) T

end DualDistance
