import Mathlib
import DepthHierarchy.Definitions.SequentCalculus
import DepthHierarchy.Definitions.OtherSystems
import DepthHierarchy.Definitions.BoundedArithmetic
import Shared.Complexity.Definitions.PolyTime
/-!
# What is proved

The size of a CNF is its number of occurrences of literals. Its variables are natural numbers, and a refutation may also use
variables that do not occur in the CNF.
-/
namespace DepthHierarchy
open ProofSystems Complexity LK Arithmetic
open scoped FirstOrder

/-! ## The sequent calculus -/

/-- **Theorem 1.1. One more level of depth can shorten a proof exponentially.** Some 3-CNF of size at most `N` has an `LK_d`
refutation of size `N^c`, while its `LK_{d-1}` refutations have size at least `2^(N^(δ/d))`. The constants do not depend on `d`. -/
def DepthSeparation : Prop :=
  ∃ (c : ℕ) (δ : ℝ), 0 < δ ∧ ∀ d N : ℕ, 1 ≤ d → 2 ^ (c * d) ≤ N →
    ∃ τ : CNF ℕ, τ.WidthAtMost 3 ∧ τ.size ≤ N ∧
      (∃ lines, LK.Refutation (Depth d) τ lines ∧ LK.size lines ≤ N ^ c) ∧
      (∀ lines, LK.Refutation (Depth (d - 1)) τ lines → (2 : ℝ) ^ (N : ℝ) ^ (δ / d) ≤ LK.size lines)

/-- **Theorem 1.2. So can one more input to the gates at the bottom.** The 3-CNF `τ d k n` has size `n^Θ(d+1)`, and can be written
down in time polynomial in its size and in `d`, `k` and `n`, hence in its size alone. It has an `LK_{d,k+1}` refutation of polynomial
size, while its `LK_{d,k}` refutations have size at least `2^n`. -/
def FanInSeparation : Prop :=
  ∃ (c : ℕ) (τ : ℕ → ℕ → ℕ → CNF ℕ),
    PolyTimeIn (fun (d, k, n) => (τ d k n).size) (fun ((d, k, n) : ℕ × ℕ × ℕ) => τ d k n) ∧
    ∀ d k n : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n →
      (τ d k n).WidthAtMost 3 ∧ n ^ (d + 1) ≤ (τ d k n).size ∧ (τ d k n).size ≤ n ^ (c * (d + 1)) ∧
      (∃ lines, LK.Refutation (DepthFanIn d (k + 1)) (τ d k n) lines ∧ LK.size lines ≤ (τ d k n).size ^ c) ∧
      (∀ lines, LK.Refutation (DepthFanIn d k) (τ d k n) lines → 2 ^ n ≤ LK.size lines)

/-! ## Other proof systems -/

/-- **Corollary 15.5.** Res(k+1) is exponentially stronger than Res(k), even when `k` is a power of the size of the 3-CNF. The
upper bound counts symbols, and the lower bound counts only lines. -/
def ResSeparation : Prop :=
  ∃ c : ℕ, ∀ k n : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n →
    ∃ τ : CNF ℕ, τ.WidthAtMost 3 ∧ τ.size ≤ n ^ c ∧
      (∃ lines, Res.Refutation (k + 1) τ lines ∧ Res.size lines ≤ n ^ c) ∧
      (∀ lines, Res.Refutation k τ lines → 2 ^ n ≤ lines.length)

/-- **Theorem 16.1.** In every Frege system for 0, ¬ and ∨, depth `d + c` is exponentially stronger than depth `d`, where `c`
depends only on the rules. The same 3-CNFs serve for all systems. -/
def FregeSeparation : Prop :=
  ∃ τ : ℕ → ℕ → CNF ℕ, ∀ F : Frege.System, F.Complete fregeBasis → ∃ c : ℕ, ∀ d n : ℕ, 1 ≤ d → c ≤ n →
    (τ d n).WidthAtMost 3 ∧ (τ d n).size ≤ n ^ (c * d) ∧
    (∃ lines, FregeRefutation F (d + c) (τ d n) lines ∧ Frege.proofSize lines ≤ (τ d n).size ^ c) ∧
    (∀ lines, FregeRefutation F d (τ d n) lines → 2 ^ n ≤ Frege.proofSize lines)

/-! ## Bounded arithmetic

Mathlib's `T ⊨ᵇ φ` says that `φ` is true in all models of `T`. By Gödel's completeness theorem, this means that `T` proves `φ`. -/

/-- **Theorem 7.1.** A ∀Σᵇ₁(α) sentence separates each theory Tⁱ₂(α) from the next. -/
def TheorySeparation : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∃ φ : Arithmetic.Formula 1, IsSigma 1 φ ∧ T₂ (i + 1) ⊨ᵇ ∀' φ ∧ ¬T₂ i ⊨ᵇ ∀' φ

/-- **Proposition 17.3 and Theorem 17.5. The subclasses of TFNP that these theories define form a strict hierarchy in the
black-box model.** Some NP search problem `P` is provably total at level `i + 1`, but every decision tree reduction from it to a
problem of level `i` has complexity at least `a^ε`, which is exponential in the length of the input `a`. -/
def SearchSeparation : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∃ P : Arithmetic.Formula 2, IsSigma 1 P ∧ EasyToCheck P ∧ ProvesTotal (i + 1) P ∧
    ∀ Q : Arithmetic.Formula 2, IsSigma 1 Q → ProvesTotal i Q →
      ∃ (ε : ℝ) (a₀ : ℕ), 0 < ε ∧ ∀ a k : ℕ, a₀ ≤ a → Reduction P a Q k → (a : ℝ) ^ ε ≤ k

end DepthHierarchy
