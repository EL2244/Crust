import TwoWeak.Definitions.Circuits
import TwoWeak.Definitions.Statistical

/-!
# Part II at one block length

The concrete results of Sections 8 to 10, with the costs of the reductions. The paper's `N` is `2 ^ n`, and its absolute
constants are given as numbers.
-/

noncomputable section
namespace TwoWeak
open Equiv Finset

/-! ## The product theorem -/

/-- The claim of Theorem 8.6 with the constant `C`, for the access model `A` and the group operation `compose`. -/
def ProductBound {Name G : Type} (C : ℕ) (A : Access Name G) (compose : List G → G) : Prop :=
  ∀ (s Q m c k : ℕ) (μ : ℕ → Law G) (ε : ℕ → ℝ) (p : G → ℝ), 0 < s → 0 < Q → 0 < m → 0 < c → 0 < k →
    (∀ j < m, A.HasCircuitSize c (μ j)) →
    (∀ j < m, A.Pseudorandom (C * k * (s + Q * m * c)) (2 * k * Q) (ε j) (μ j)) →
    A.IsTest s Q p →
    A.advantage ((factors μ m).map compose) p ≤
      (∏ j ∈ range m, ε j) + (A.deviation p + 1 / √k) * ∑ j ∈ range (m - 1), ∏ i ∈ range j, ε i

/-- **Theorem 8.6.** In each of the three groups, advantages multiply, up to the deviation of the acceptance probability and the
error of estimating it from `k` runs. -/
def ProductTheorem : Prop :=
  (∀ n ℓ, ProductBound (10 ^ 8) (functionAccess n ℓ) List.sum) ∧
    (∀ sides n, ProductBound (10 ^ 8) (permutationAccess sides n) List.prod) ∧
    (∀ S n, ProductBound (10 ^ 8) (unitaryAccess S n) List.prod)

/-! ## Concentration -/

/-- **Lemma 8.11.** A distinguisher with few queries accepts almost all unitaries with about the same probability. -/
def ConcentrationForUnitaries : Prop :=
  ∀ S (n s Q : ℕ) p, 2 ≤ n → (unitaryAccess S n).IsTest s Q p →
    (unitaryAccess S n).deviation p ≤ 4.4 * Q / √(2 ^ n - 2)

/-- **Proposition 9.3(a).** The same holds for functions, on average over a whitening key. -/
def ConcentrationForFunctions : Prop :=
  ∀ (n ℓ s Q : ℕ) p, (functionAccess n ℓ).IsTest s Q p →
    (functionAccess n ℓ).deviation (fun f => (unif (Block n)).ex fun u => p (withOffset u f)) ≤
      28 * Q ^ 2 * ℓ ^ 2 / (2 ^ n : ℝ) ^ (1 / 3 : ℝ)

/-- **Proposition 9.3(b).** The same holds for permutations, on average over a whitening key at each end. -/
def ConcentrationForPermutations : Prop :=
  ∀ sides (n s Q : ℕ) p, 2 ≤ n → (permutationAccess sides n).IsTest s Q p →
    (permutationAccess sides n).deviation (fun π => (unif (Block n × Block n)).ex fun u => p (withOffsets u.1 u.2 π)) ≤
      60000 * Q ^ 2 * n ^ 4 / (2 ^ n : ℝ) ^ (1 / 3 : ℝ)

/-- **The end of Section 8.** Theorem 8.6 and Lemma 8.11 together bound the advantage against a product of unitaries. -/
def ConcreteProductOfUnitaries : Prop :=
  ∀ S (n s Q m c k : ℕ) (μ : ℕ → Law (Unitary n)) (ε : ℝ) p, 2 ≤ n → 0 < s → 0 < Q → 0 < m → 0 < c → 0 < k → 0 ≤ ε → ε < 1 →
    let A := unitaryAccess S n
    (∀ j < m, A.HasCircuitSize c (μ j)) →
    (∀ j < m, A.Pseudorandom (10 ^ 8 * k * (s + Q * m * c)) (2 * k * Q) ε (μ j)) →
    A.IsTest s Q p →
    A.advantage ((factors μ m).map List.prod) p ≤ ε ^ m + 1 / (1 - ε) * (1 / √k + 4.4 * Q / √(2 ^ n - 2))

/-! ## Cascades without whitening keys -/

/-- **Theorem 10.1.** If each of `m` ciphers is `ε`-pseudorandom against about `k` times as many queries as the distinguisher
makes, then their cascade obeys Tessaro's bound, up to a term of order `1/√k + 1/√N`. -/
def ConcretePlainCascade : Prop :=
  ∀ sides (n s Q m c k : ℕ) (μ : ℕ → Law (Perm (Block n))) (ε : ℝ) p,
    3 ≤ n → 0 < s → 0 < Q → 2 * Q < 2 ^ n → 0 < m → 0 < c → 0 < k → 0 ≤ ε → ε < 1 →
    let A := permutationAccess sides n
    let Q' := 2 * k * Q
    (∀ j < m, A.HasCircuitSize c (μ j)) →
    (∀ j < m, A.Pseudorandom (10 ^ 9 * k * (s + Q * m * c + 10 ^ 9 * Q * Q' * n ^ 7)) Q' ε (μ j)) →
    A.IsTest s Q p →
    A.advantage ((factors μ m).map List.prod) p ≤ cascadeBound m ε + 2 / (1 - ε) * (1 / √k + 1 / √(2 ^ n))

/-- **After Theorem 10.1.** The bound also holds for the unbounded distinguishers of Part I. -/
def StatisticalPlainCascade : Prop :=
  ∀ sides (n Q m k : ℕ) (μ : ℕ → Law (Perm (Block n))) (ε : ℝ), 3 ≤ n → 0 < Q → 2 * Q < 2 ^ n → 0 < m → 0 < k → 0 ≤ ε → ε < 1 →
    let O π := (permutationAccess sides n).oracle π ()
    (∀ j < m, Secure O (2 * k * Q) ε (μ j)) →
    Secure O Q (cascadeBound m ε + 2 / (1 - ε) * (1 / √k + 1 / √(2 ^ n))) ((factors μ m).map List.prod)

/-- **Proposition 10.5.** For each multiple `ε < 1` of `1/N`, some random permutation at statistical distance `ε` from uniform
attains the bound, against a distinguisher that makes one classical query, at `0`, and accepts the answers in a set `T`. -/
def OneClassicalQueryAttainsTheBound : Prop :=
  ∀ (n : ℕ) (ε : ℝ), 1 ≤ n → ε < 1 → (∃ i : ℕ, ε = i / 2 ^ n) →
    ∃ (μ : Law (Perm (Block n))) (T : Set (Block n)), statDist μ (unif _) = ε ∧ ∀ m, 1 ≤ m →
      cascadeBound m ε - 1 / (2 ^ n - 1) ≤ ((power μ m).pr fun π => π 0 ∈ T) - (unif (Perm (Block n))).pr fun π => π 0 ∈ T

end TwoWeak
