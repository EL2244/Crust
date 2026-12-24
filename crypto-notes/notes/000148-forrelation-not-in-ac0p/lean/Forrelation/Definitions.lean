import Mathlib
import Shared.Algebra.MvPolynomial.Defs
import Shared.Complexity.Definitions.Circuit
import Shared.Complexity.Definitions.Promise
import Shared.Probability.Fourier.Definitions

/-!
# Definitions

Forrelation, probabilistic degree, the score, and the polynomial hierarchy with counting modulo `p`. Circuits, oracle machines,
quantum algorithms, finite distributions and Fourier coefficients are those of the shared library, and the rest is Mathlib's.
As in the paper, the bit `b` stands for the sign `bitSign b = (-1)ᵇ`.
-/

noncomputable section
namespace Forrelation
open Complexity Matrix

/-! ## Forrelation -/

/-- The positions in a list of length `N = 2 ^ k`. -/
abbrev Position (k : ℕ) : Type := Fin k → Bool

/-- The `2 N` variables: `(false, i)` is entry `i` of the first list, and `(true, j)` is entry `j` of the second. -/
abbrev Variable (k : ℕ) : Type := Bool × Position k

/-- Two lists of `N = 2 ^ k` bits. -/
abbrev Input (k : ℕ) : Type := Variable k → Bool

/-- The `N × N` Walsh–Hadamard matrix, with the entries `(-1) ^ ⟨i, j⟩ / √N`. -/
def walshHadamard (k : ℕ) : Matrix (Position k) (Position k) ℝ :=
  of fun i j => (∏ a, bitSign (i a && j a)) / √(2 ^ k)

/-- The forrelation `xᵀ H y / N` of two lists of signs. -/
def forr {k : ℕ} (z : Input k) : ℝ :=
  (fun i => bitSign (z (false, i))) ⬝ᵥ (walshHadamard k *ᵥ fun j => bitSign (z (true, j))) / 2 ^ k

/-- The problem Forrelation, for lists of length `2 ^ k`. -/
def forrelation (k : ℕ) : PromiseProblem (Input k) where
  yes := {z | 3 / 5 ≤ forr z}
  no := {z | |forr z| ≤ 1 / 100}
  disjoint z (yes : 3 / 5 ≤ forr z) (no : |forr z| ≤ 1 / 100) := by linarith [le_abs_self (forr z)]

/-! ## Polynomials -/

/-- The problem `A` has probabilistic degree at most `d` over `K`: some random polynomial of degree at most `d` takes exactly
the right value with probability at least 2/3, at every input that satisfies the promise. -/
def ProbDegreeLE (K : Type) [Field K] {ι : Type} (A : PromiseProblem (ι → Bool)) (d : ℕ) : Prop :=
  ∃ μ : Law (MvPolynomial ι K), (∀ P ∈ μ.support, P.totalDegree ≤ d) ∧
    (∀ x ∈ A.yes, 2 / 3 ≤ μ.pr fun P => MvPolynomial.eval (cubePoint x) P = 1) ∧
    (∀ x ∈ A.no, 2 / 3 ≤ μ.pr fun P => MvPolynomial.eval (cubePoint x) P = 0)

/-- The bound on the level-two sum at degree `d`. -/
def Ξ (d : ℕ) : ℝ := 2 * 10 ^ 8 * d ^ 3 * (4 + Real.logb 2 d)

/-! ## The score -/

/-- The Hilbert function `w(r)`: the dimension of the space of the products of `P` with the functions of degree at most `r` on
the cube. -/
def hilbert {K ι : Type} [Field K] (P : (ι → Bool) → K) (r : ℕ) : ℕ :=
  Module.finrank K ((lowDegreeIn cubePoint r).map (LinearMap.mulLeft K P))

/-- **Definition 3.1.** The score of `P`, for `0 < q < 1`. -/
def score {K : Type} [Field K] {n : ℕ} (q : ℝ) (P : (Fin n → Bool) → K) : ℝ :=
  (1 - q) / (1 + q) ^ n * ∑' r, q ^ r * hilbert P r

/-! ## The polynomial hierarchy with counting -/

/-- The number of strings `y` of length `m(|x|)` for which the pair `(x, y)` is in `B`. -/
def witnesses (B : Lang) (m : Polynomial ℕ) (x : List Bool) : ℕ :=
  Nat.card {y : Fin (m.eval x.length) → Bool // encode (x, List.ofFn y) ∈ B}

/-- `ModPH p O L` says that `L` is in the polynomial hierarchy with counting modulo `p`, relative to the oracle `O`. This is
the smallest class that contains `Pᴼ` and is closed under the quantifiers ∃, ∀ and Modₚ. -/
inductive ModPH (p : ℕ) (O : Lang) : Lang → Prop
  | polyTime {L} : L ∈ PWith {O} → ModPH p O L
  | some {B} (m : Polynomial ℕ) : ModPH p O B →
      ModPH p O {x | ∃ y : List Bool, y.length = m.eval x.length ∧ encode (x, y) ∈ B}
  | all {B} (m : Polynomial ℕ) : ModPH p O B →
      ModPH p O {x | ∀ y : List Bool, y.length = m.eval x.length → encode (x, y) ∈ B}
  | mod {B} (m : Polynomial ℕ) : ModPH p O B → ModPH p O {x | ¬ p ∣ witnesses B m x}

/-- BPP relative to the oracle `O`: a test in `Pᴼ` gives the right answer for at least 2/3 of the random strings. -/
def BPPWith (O : Lang) : Set Lang :=
  {L | ∃ V ∈ PWith {O}, ∃ c, ∀ x, 2 / 3 ≤ coinProb (poly c x.length) fun r => (encode (x, r) ∈ V ↔ x ∈ L)}

end Forrelation
