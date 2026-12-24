import SumsOfProducts.Definitions
import Shared.Algebra.MvPolynomial.Defs
import Shared.Complexity.Definitions.BooleanMeasures
import Shared.Complexity.Definitions.CircuitClasses

/-!
# Every shallow function is a short sum of products: the statements

First comes the theorem, then the steps of its proof, and then the facts that put it in perspective. Nothing is assumed.
The notation `∀ᶠ n in atTop` means "for all large `n`".
-/

namespace SumsOfProducts

open Filter Real

/-! ## The theorem -/

/-- **Theorem 1.3.** Once there are `(log n) ^ c` blocks, a function of depth `d log n` is a sum of `2 ^ n ^ (1 - ε)`
products. -/
def ShallowFunctionsAreShortSums : Prop :=
  ∀ d : ℝ, ∃ c : ℕ, ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, logb 2 n ^ c ≤ T →
    ∀ f : BoolFun (Fin n), HasDepth f (d * logb 2 n) → IsSumOfProducts T ((n : ℝ) ^ (1 - ε)) f

/-- Theorem 1.3 for the circuits of the shared library, of any size. -/
def ShallowCircuitsAreShortSums : Prop :=
  ∀ d : ℝ, ∃ c : ℕ, ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, logb 2 n ^ c ≤ T →
    ∀ (f : (Fin n → Bool) → Bool) (D : ℕ), D ≤ d * logb 2 n → Complexity.InDepth f D →
      IsSumOfProducts T ((n : ℝ) ^ (1 - ε)) fun x => if f (fun i => x i = 1) then 1 else 0

/-- Theorem 1.3 for De Morgan formulas of polynomial size and any depth. -/
def SmallFormulasAreShortSums : Prop :=
  ∀ a : ℕ, ∃ c : ℕ, ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, logb 2 n ^ c ≤ T →
    ∀ F : Complexity.DeMorganFormula (Fin n), F.size ≤ n ^ a →
      IsSumOfProducts T ((n : ℝ) ^ (1 - ε)) fun x => if F.eval (fun i => x i = 1) then 1 else 0

/-- Theorem 1.3 for the class `NC¹`, as the shared library defines it by circuits. -/
def NC1HasShortSums : Prop :=
  ∀ L ∈ Complexity.NC 1, ∃ c : ℕ, ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, logb 2 n ^ c ≤ T →
    IsSumOfProducts T ((n : ℝ) ^ (1 - ε)) fun x => if Complexity.atLength L n (fun i => x i = 1) then 1 else 0

/-- Section 5. The theorem holds for a constant number of layers of polynomially many arbitrary gates with
`n ^ (1 / 10)` arguments. -/
def LayeredFunctionsAreShortSums : Prop :=
  ∀ r A : ℕ, ∃ c : ℕ, ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, logb 2 n ^ c ≤ T →
    ∀ f : BoolFun (Fin n), IsLayered r (n ^ A) ⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊ f → IsSumOfProducts T ((n : ℝ) ^ (1 - ε)) f

/-! ## The steps -/

/-- A formula of logarithmic depth can be cut into a constant number of such layers. -/
def ShallowFunctionsAreLayered : Prop :=
  ∀ d : ℝ, ∃ r A : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ f : BoolFun (Fin n), HasDepth f (d * logb 2 n) → IsLayered r (n ^ A) ⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊ f

/-- The game of Section 2. There are `t` players with blocks on their foreheads, and polynomially many gates whose
arguments are `K` parities of the input. One digest, of `K t` bits and constant degree, serves them all: each gate is a
function of the digest, plus one bit for each player, which that player works out in silence. -/
def OneDigestForManyGates : Prop :=
  ∀ A : ℕ, ∃ D : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (n K : ℕ) (B : Fin t → Set (Fin n)), DisjointBlocks B → K ≤ t ^ A →
    ∀ args : Fin (t ^ A) → (Fin n → 𝔽₂) →ₗ[𝔽₂] (Fin K → 𝔽₂),
      ∃ digest : (Fin n → 𝔽₂) → (Fin (K * t) → 𝔽₂), (∀ k, HasDegreeLE (fun x => digest x k) D) ∧
        ∀ (j : Fin (t ^ A)) (gate : BoolFun (Fin K)),
          ∃ (ofDigest : BoolFun (Fin (K * t))) (share : Fin t → BoolFun (Fin n)),
            (∀ i, Ignores (share i) (B i)) ∧ ∀ x, gate (args j x) = ofDigest (digest x) + ∑ i, share i x

/-- The first step, as Section 1 states it. There are `n ^ (1 / 10)` players, each with a fixed view of `n ^ (1 - δ)`
parities, who can compute any function of depth `d log n` by announcing `n ^ (1 / 5)` bits. -/
def SmallViewsSuffice : Prop :=
  ∀ d : ℝ, ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ (K σ : ℕ) (V : Fin K → (Fin n → 𝔽₂) →ₗ[𝔽₂] (Fin σ → 𝔽₂)),
      K ≤ (n : ℝ) ^ (1 / 10 : ℝ) ∧ σ ≤ (n : ℝ) ^ (1 - δ) ∧
      ∀ f : BoolFun (Fin n), HasDepth f (d * logb 2 n) → HasProtocol (fun a x => V a x) ((n : ℝ) ^ (1 / 5 : ℝ)) f

/-- **Theorem 6.3**, the first step in full. There are `K` views of `σ ≤ n / K ^ (1 / e)` parities of `k` such that
every layered function of `(k, x)` is a sum of `2 ^ K ^ 2` disjoint products with one factor for each view. Every factor
sees all of `x`, and has a branching program of size `2 ^ K ^ 3`. -/
def NormalForm : Prop :=
  ∀ r A : ℕ, ∃ e ≥ 1, ∀ᶠ K : ℕ in atTop, ∀ n, K ≤ n → n ≤ K ^ A →
    ∃ (σ : ℕ) (V : Fin K → (Fin n → 𝔽₂) →ₗ[𝔽₂] (Fin σ → 𝔽₂)), σ ^ e * K ≤ n ^ e ∧
      ∀ p ≤ K ^ A, ∀ f : BoolFun (Fin n ⊕ Fin p), IsLayered r (K ^ A) K f →
        ∃ χ : (Fin (K ^ 2) → 𝔽₂) → Fin K → BoolFun (Fin σ ⊕ Fin p),
          (∀ μ a, HasBranchingProgram (2 ^ K ^ 3) (χ μ a)) ∧
          ∀ k x,
            let product μ := ∏ a, χ μ a (Sum.elim (V a k) x)
            f (Sum.elim k x) = ∑ μ, product μ ∧ ∀ μ μ', product μ = 1 → product μ' = 1 → μ = μ'

/-- **Proposition 6.4**, the second step. A product of `m ^ h` arbitrary functions of `σ` parities each is a short sum
of products for `m ℓ ^ C` blocks. In the application `ℓ` is `log n` and `m` is a power of `ℓ`. -/
def FromViewsToBlocks : Prop :=
  ∃ C ≥ 1, ∀ᶠ ℓ : ℕ in atTop, ∀ m h σ K T : ℕ, ∀ Λ : ℝ, 2 ≤ m → 1 ≤ h → 1 ≤ σ →
    m ^ h ≤ 2 ^ ℓ → ℓ ^ (C * h) * σ ≤ 2 ^ ℓ →
    K ≤ m ^ h → m * ℓ ^ C ≤ T → (ℓ ^ C * (m ^ h + m * ℓ ^ (C * h) * σ) : ℕ) ≤ Λ →
    ∀ (X : Type) [Finite X] (V : Fin K → (X → 𝔽₂) →ₗ[𝔽₂] (Fin σ → 𝔽₂)) (χ : Fin K → BoolFun (Fin σ)),
      IsSumOfProducts T Λ fun x => ∏ a, χ a (V a x)

/-! ## Most functions -/

/-- With `T ≥ 2` blocks, every function is a sum of `2 ^ (n / T)` products. -/
def EveryFunctionIsASum : Prop :=
  ∀ n T : ℕ, 2 ≤ T → ∀ f : BoolFun (Fin n), IsSumOfProducts T (n / T : ℝ) f

/-- For any `T` blocks of `⌊n / T⌋` variables, almost none of the `2 ^ 2 ^ n` functions is a much shorter sum. -/
def RandomFunctionsAreLongSums : Prop :=
  ∀ (n T : ℕ) (B : Fin T → Set (Fin n)) (Λ : ℝ), (∀ i, n / T ≤ (B i).ncard) → Λ ≤ (n / T : ℕ) - logb 2 T - 1 →
    {f | IsSumOnBlocks B Λ f}.ncard ≤ 2 ^ 2 ^ (n - 1)

/-- **Proposition 1.2.** -/
def FewFunctionsAreShorterSums : Prop :=
  ∀ (n T : ℕ) (Λ : ℝ), Λ ≤ (n / T : ℕ) - logb 2 T - 1 →
    {f : BoolFun (Fin n) | IsSumOfProducts T Λ f}.ncard ≤ 2 ^ 2 ^ (n - 1)

/-! ## Two blocks, and numbers on foreheads -/

/-- Nothing like the theorem holds for two blocks. Equality of two strings of `m` bits is shallow and takes `2 ^ m`
products. -/
def TwoBlocksAreTooFew : Prop :=
  ∀ m : ℕ, HasDepth (equality m) (logb 2 m + 2) ∧ ∀ Λ, IsSumOnBlocks (halves m) Λ (equality m) → m ≤ Λ

/-- A protocol of `Λ` bits, for players with the blocks on their foreheads, gives a sum of `2 ^ Λ` disjoint products. -/
def ProtocolsGiveSums : Prop :=
  ∀ (X : Type) (T : ℕ) (B : Fin T → Set X) (Λ : ℝ) (f : BoolFun X),
    HasProtocol (fun i => foreheadView (B i)) Λ f → IsDisjointSumOnBlocks B Λ f

/-- Products that cancel can do much better than disjoint ones. The inner product is a sum of `m` products, and takes
`2 ^ m - 1` if they must be disjoint. -/
def CancellationHelps : Prop :=
  ∀ m : ℕ, IsSumOnBlocks (halves m) (logb 2 m) (innerProduct m) ∧
    ∀ Λ, IsDisjointSumOnBlocks (halves m) Λ (innerProduct m) → (2 : ℝ) ^ m - 1 ≤ (2 : ℝ) ^ Λ

end SumsOfProducts
