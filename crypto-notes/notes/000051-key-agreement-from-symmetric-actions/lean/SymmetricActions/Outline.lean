import SymmetricActions.Statements
import SymmetricActions.Calculus.Derivation
import SymmetricActions.Classes.Sortable
import Shared.Complexity.PolyTime.Calculus.Basic

/-! # The four steps of the proof

1. `RotationIsDerivable`: the claims with which a layout starts imply its conclusion, by a short explicit derivation.
2. `FalseSymmetryGivesKey`: the parties run this derivation for a list of layouts. An eavesdropper who learns the key
   gives tests for which none of these layouts is a false symmetry.
3. `EnoughLayouts`: if the list is rich enough and has no false symmetry, then the points can be sorted into small classes.
4. `SortingSolves`: then a quantum circuit finds the relabeling.
-/

noncomputable section
namespace SymmetricActions
open Equiv Filter Complexity Cryptography MulAction

/-! ## Tests -/

/-- A test reads the common input, and an object on which `k` points have been painted. -/
abbrev Test (A : Action) (n k : ℕ) : Type := A.Object n × A.Object n × (Fin k → Fin n) → Law F2

variable {A : Action} {n k : ℕ}

/-- The probability that the test accepts when the points `u` of `y` are painted, and `y` is then shuffled. -/
def acceptance (test : Test A n k) (x y : A.Object n) (u : Fin k → Fin n) : ℝ :=
  (unif (Perm (Fin n))).ex fun g => (test (x, g • y, g ∘ u)).pr (· = 1)

/-- A claim about `x` looks true if no test tells its sources from its targets by a gap of `γ`. -/
def LooksTrue (tests : List (Test A n k)) (γ : ℝ) (x : A.Object n) (ρ : Claim n) : Prop :=
  ∀ test ∈ tests, ∀ u v : Fin k → Fin n, (∀ i, (u i, v i) ∈ ρ) → |acceptance test x x u - acceptance test x x v| < γ

/-! ## The steps -/

/-- **Step 1** (Theorem 10.2, a form of Babai's lemma on unaffected stabilizers). Let the clusters have bounded size, and
let there be `n ^ (1 / r)` cells. Then the conclusion of a layout can be derived from a formula that is satisfied whenever
the layout looks symmetric. -/
def RotationIsDerivable : Prop :=
  ∀ ζ r : ℕ, ∃ n₀ : ℕ, ∀ (α : Type) (e : α → Tree) (n : α → ℕ) (L : ∀ a, Layout (n a)), PTime e n → PTime e L →
    (∀ a, (L a).Valid ∧ (L a).ζ ≤ ζ ∧ n₀ ≤ n a ∧ n a ≤ (L a).cells.length ^ r) →
    ∃ premise : ∀ a, Formula (n a), (∀ a Λ, (L a).LooksSymmetric Λ → (premise a).SatisfiedBy Λ) ∧
      Derives e premise fun a => .claim (L a).conclusion

/-- The input of a machine that may work for time polynomial in `n` and `n ^ d n`. -/
def clock (d : ℕ → ℕ) (n : ℕ) : Tree := enc (n, n ^ d n)

@[ptime] theorem ptime_degree {d : ℕ → ℕ} : PTime (clock d) fun n => n := PTree.self.fst

/-- Parties with that much time can use these layouts: they can list them, Step 1 applies to them, and Bob can test each
conclusion, because it leaves only `d n` points free. -/
structure Usable (d : ℕ → ℕ) (layouts : ∀ n, List (Layout n)) : Prop where
  slack : PTime enc d
  listed : PTime (clock d) layouts
  valid : ∃ ζ r : ℕ, ∀ n, ∀ L ∈ layouts n, L.Valid ∧ L.ζ ≤ ζ ∧ n ≤ L.cells.length ^ r
  testable : ∀ n, ∀ L ∈ layouts n, (L.points ∪ L.rest)ᶜ.card ≤ d n

/-- **Step 2** (Theorem 8.14, with Constructions 13.1 and 15.1). The tests depend on Eve but not on the object. -/
def FalseSymmetryGivesKey : Prop :=
  ∀ d layouts, Usable d layouts →
    ∃ P : ∀ n, BlackBoxParties n, BlackBoxParties.RunIn (fun n => n ^ d n) P ∧ SecureOnlyIfHard d P ∧
      ∀ A : Action, A.IsEfficient → ∀ Q : QuantumModel, ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
        (∀ x, (((P n).acting (A.Object n)).on x).error ≤ 1 / 2 ^ n) ∧
        ∀ k, d n < k → k ≤ n → (∀ L ∈ layouts n, L.points.card < k) →
          ∀ (eve : ((P n).acting (A.Object n)).Eavesdropper) (S : ℝ), 1 ≤ S → Q.Computes eve S →
            ∃ tests : List (Test A n k), tests.length ≤ n ^ (C * k) ∧
              (∀ test ∈ tests, Q.Computes test (S * (n : ℝ) ^ (C * k))) ∧
              ∀ x (η : ℝ), 1 / 2 ^ n ≤ η → η ≤ ((P n).acting (A.Object n)).advantage x eve → ∀ L ∈ layouts n,
                ¬L.IsFalseSymmetry (stabilizer _ x) (LooksTrue tests (η / (n : ℝ) ^ (C * k)) x)

/-- **Step 3,** for parties who have time `n ^ O(d n)` and a solver that has time `2 ^ O(b n)`. It holds for `d = 0` and
`b = δ n` (Sections 14 and 15), and for `d = √n` and `b = n ^ e` with `e > 1/2` (Section 13). -/
def EnoughLayouts (d : ℕ → ℕ) (b : ℕ → ℝ) : Prop :=
  ∃ layouts, Usable d layouts ∧ ∀ C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ k, Nat.sqrt n < k ∧ k ≤ n ∧ (n : ℝ) ^ (C * k) ≤ 2 ^ b n ∧ (∀ L ∈ layouts n, L.points.card < k) ∧
      ∀ K looksTrue, (∀ L ∈ layouts n, ¬L.IsFalseSymmetry K looksTrue) → Sortable K looksTrue k (b n)

/-- **Step 4** (Sections 11 and 12). The solver depends on the tests but not on the object. -/
def SortingSolves : Prop :=
  ∀ A : Action, A.IsEfficient → ∀ Q : QuantumModel, ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ k, Nat.sqrt n < k → k ≤ n →
    ∀ (tests : List (Test A n k)) (S γ b : ℝ), 1 ≤ S → 1 / 2 ^ n ^ 3 ≤ γ → γ ≤ 1 → 0 ≤ b → b ≤ n →
      (∀ test ∈ tests, Q.Computes test S) →
      ∃ solver : Solver A n, Q.Computes solver ((tests.length + (n : ℝ) ^ k) ^ C * (S / γ ^ 2 + 2 ^ (3 * b))) ∧
        ∀ x, Sortable (stabilizer _ x) (LooksTrue tests γ x) k b →
          ∀ g : Perm (Fin n), 1 - 1 / 2 ^ n ≤ success solver x (g • x)

end SymmetricActions
