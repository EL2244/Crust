import DegreeFalls.Definitions
import Shared.Probability.Definitions

/-!
# The results on random systems (Sections 1 to 7)

`(unif Ω).pr E` is the probability that a uniform element of `Ω` has the property `E`.
The results on MinRank are in `MinRank/Statements.lean`.
-/

namespace DegreeFalls
open Finset

/-- **The main result.** For `n ≪ M ≪ n²`, a system of `M` random quadratic equations in `n` bits has no degree fall
up to the degree `(1 - ε) n² / (8M)`. Only the quadratic parts have to be random. The linear and constant terms may be
chosen after these are seen, for instance so as to plant a solution. -/
def NoEarlyDegreeFalls : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ n M : ℕ, 0 < n → C * n ≤ M → M ≤ (n : ℝ) ^ 2 / C →
    (unif (Quadratics M n)).pr (fun f => ∃ F, f.ArePartsOf F ∧ HasDegreeFall F ⌊(1 - ε) * (n : ℝ) ^ 2 / (8 * M)⌋₊)
      ≤ (2 : ℝ) ^ (-(ε * M / 4))

/-- **That degree is the predicted one.** In the same range, the series `(1 + z)ⁿ / (1 + z²)ᴹ` turns negative at a
degree within a factor `1 ± ε` of `n² / (8M)`. So, to leading order, a random system is regular for as long as the
series allows. That an attack succeeds at this degree is not claimed. -/
def PredictedDegree : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ n M : ℕ, 0 < n → C * n ≤ M → M ≤ (n : ℝ) ^ 2 / C →
    (∀ d : ℕ, d ≤ (1 - ε) * (n : ℝ) ^ 2 / (8 * M) → 0 < predicted M n d) ∧
    ∃ d : ℕ, d ≤ (1 + ε) * (n : ℝ) ^ 2 / (8 * M) ∧ predicted M n d < 0

/-- **The counterpart for bilinear equations.** For `m + n ≪ M ≪ mn`, a system of `M` random bilinear equations has no
degree fall up to the total degree `(1 - ε) mn / (2M)`. -/
def NoEarlyBilinearFalls : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ m n M : ℕ, 0 < M → C * (m + n) ≤ M → M ≤ (m * n : ℝ) / C →
    (unif (Bilinears M m n)).pr (fun f => ∃ F, f.ArePartsOf F ∧ HasDegreeFall F ⌊(1 - ε) * (m * n / (2 * M))⌋₊)
      ≤ (2 : ℝ) ^ (-(ε * M / 4))

/-- **Theorem 1.1.** The threshold for the regularity of quadratic forms is `n² / (8M)`:
(a) almost every list is regular a little below it, and (b) no list is regular a little above it. -/
def QuadraticThreshold : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ n M : ℕ, 0 < n → C * n ≤ M → M ≤ (n : ℝ) ^ 2 / C →
    (unif (Quadratics M n)).pr (fun f => ¬ f.RegularUpTo ⌊(1 - ε) * (n : ℝ) ^ 2 / (8 * M)⌋₊)
      ≤ (2 : ℝ) ^ (-(ε * M / 4)) ∧
    ∀ (f : Quadratics M n) (D : ℕ), (1 + ε) * (n : ℝ) ^ 2 / (8 * M) ≤ D → ¬ f.RegularUpTo D

/-- **Theorem 1.2.** The threshold for the regularity of bilinear forms is the curve `(√a + √b)² = mn / M`:
(a) almost every list is regular in all bidegrees a little below it, and (b) no list is regular a little above it. -/
def BilinearThreshold : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ m n M : ℕ, 0 < M → C * (m + n) ≤ M → M ≤ (m * n : ℝ) / C →
    (unif (Bilinears M m n)).pr
        (fun f => ∃ a b : ℕ, (√a + √b) ^ 2 ≤ (1 - ε) * (m * n / M) ∧ ¬ f.RegularUpTo a b)
      ≤ (2 : ℝ) ^ (-(ε * M / 4)) ∧
    ∀ (f : Bilinears M m n) (a b : ℕ), 1 ≤ a → 1 ≤ b → (1 + ε) * (m * n / M) ≤ (√a + √b) ^ 2 → ¬ f.RegularUpTo a b

/-- **Lemma 5.1.** If the quadratic parts are regular up to `D`, then there is no degree fall. What is derived within
degree `D` is already in the Macaulay matrix, and it is never a contradiction or even a nonzero linear equation. -/
def RegularityExcludesFalls : Prop :=
  ∀ (n M D : ℕ) (f : Quadratics M n) (F : Fin M → BoolPoly (Fin n)), 2 ≤ D → f.ArePartsOf F → f.RegularUpTo D →
    ¬ HasDegreeFall F D ∧ ∀ P, Derivable F D P → P ∈ Mac F D ∧ (HasDegreeLE P 1 → P = 0)

/-- **Equation (1.1).** For as long as the forms are regular, the series counts the independent monomials. -/
def SeriesCountsMonomials : Prop :=
  ∀ (n M d : ℕ) (f : Quadratics M n), f.RegularUpTo d → f.independentMonomials d = predicted M n d

/-- **Regularity is bound to break down.** At every size the series has a negative coefficient, and no list of forms is
regular up to a degree at which it is negative. -/
def RegularityBreaksDown : Prop :=
  ∀ n M : ℕ, 0 < M →
    (∃ d, predicted M n d < 0) ∧ ∀ d, predicted M n d < 0 → ∀ f : Quadratics M n, ¬ f.RegularUpTo d

/-- Except with probability `2⁻⁶⁴`, `M` random forms in `n` variables are regular up to the degree `proved`. The series
is positive up to the degree `allowed` and then turns negative, and no list of forms is regular beyond that degree. -/
def AtSize (M n proved allowed : ℕ) : Prop :=
  (unif (Quadratics M n)).pr (fun f => ¬ f.RegularUpTo proved) ≤ 1 / 2 ^ 64 ∧
  (∀ d ≤ allowed, 0 < predicted M n d) ∧ predicted M n (allowed + 1) < 0 ∧
  ∀ f : Quadratics M n, ¬ f.RegularUpTo (allowed + 1)

/-- **The two finite sizes** of Section 1. -/
def FiniteSizes : Prop := AtSize 300000 10000 40 48 ∧ AtSize 10000 1000 11 17

/-- **Fewer equations.** With `M = n` equations, or any number `M = O(n)`, a random system is regular and has no
degree fall up to a degree proportional to `n`. -/
def LinearlyManyEquations : Prop :=
  ∀ A : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n M : ℕ, M ≤ A * n →
    (unif (Quadratics M n)).pr (fun f => ¬ f.RegularUpTo ⌊c * n⌋₊ ∨ ∃ F, f.ArePartsOf F ∧ HasDegreeFall F ⌊c * n⌋₊)
      ≤ 1 / 2 ^ n

/-- **Theorem 2.1. One example is enough.** If a single list of `M + s` binary forms is regular, then so are all lists
of `M` forms but a fraction `ρ / 2ˢ`, where `ρ` counts the monomials up to the degree in question. -/
def OneExampleIsEnough : Prop :=
  (∀ n M s D : ℕ, 2 ≤ D → (∃ f : Quadratics (M + s) n, f.RegularUpTo D) →
    (unif (Quadratics M n)).pr (fun f => ¬ f.RegularUpTo D) ≤ monomialsUpTo n D / 2 ^ s) ∧
  (∀ m n M s a b : ℕ, 1 ≤ a → 1 ≤ b → (∃ f : Bilinears (M + s) m n, f.RegularUpTo a b) →
    (unif (Bilinears M m n)).pr (fun f => ¬ f.RegularUpTo a b) ≤ monomialsUpTo m a * monomialsUpTo n b / 2 ^ s)

/-- **Proposition 6.1. The examples from a curve.** Some list of `N - w` bilinear forms is regular up to `(a, b)` if the
three inequalities (6.1) hold. The forms come from `N` points on a curve with maps of the degrees `kx`, `ky` and
`min kx ky`, and are cut down by `w` parity checks. -/
def ExamplesFromACurve : Prop :=
  ∀ m n a b kx ky w N : ℕ, 1 ≤ a → 1 ≤ b → Odd kx → Odd ky → 3 ≤ kx → 3 ≤ ky → w < N →
    N ≤ kx * (m - a - ky * b : ℤ) → N ≤ ky * (n - b - kx * a : ℤ) → N ≤ (min kx ky : ℕ) * (w - kx * a - ky * b : ℤ) →
    ∃ f : Bilinears (N - w) m n, f.RegularUpTo a b

end DegreeFalls
