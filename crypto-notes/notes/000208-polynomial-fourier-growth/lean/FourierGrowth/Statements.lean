import FourierGrowth.Definitions
/-!
# Statements

The results of the paper, with its constants. All of them are proved without assumptions.
-/
namespace FourierGrowth
open Complexity Real Filter Shared.Quantum

/-! ## Polynomials -/

/-- **Theorem 1.1.** A Boolean function of degree `d` over any field has noisy norm at most 1 at ρ = 1/(11d²). So its
Fourier coefficients at level `k` sum, in absolute value, to at most (11d²)^k. -/
def PolynomialGrowth : Prop :=
  ∀ (K : Type) [Field K] (n d : ℕ) (f : (Fin n → Bool) → Bool), 2 ≤ d → HasDegree K f d →
    noisyNorm (rho d) (plusMinus f) ≤ 1 ∧ ∀ k, Cube.levelL1 (plusMinus f) k ≤ (11 * (d : ℝ) ^ 2) ^ k

/-- **Theorem 5.1.** The same for the normalized rank of a matrix of polynomials that is idempotent at every point of
the cube. -/
def MatrixGrowth : Prop :=
  ∀ (K : Type) [Field K] (n d R : ℕ) (P : Matrix (Fin R) (Fin R) (MvPolynomial (Fin n) K)), 2 ≤ d →
    (∀ i j, (P i j).totalDegree ≤ d) → (∀ x, valueAt P x * valueAt P x = valueAt P x) →
    let mean := (unif (Fin n → Bool)).ex (normalizedRank P)
    ∑ k ∈ Finset.Icc 1 n, rho d ^ k * Cube.levelL1 (normalizedRank P) k ≤ min mean (1 - mean)

/-- **Behind enough noise, a polynomial is exactly a random parity.** There is one way to choose a set of positions
and a negation at random such that, on every input, the XOR of these positions is distributed as the noisy `f`. -/
def NoisyPolynomialIsRandomParity : Prop :=
  ∀ (K : Type) [Field K] (n d : ℕ) (f : (Fin n → Bool) → Bool), 2 ≤ d → HasDegree K f d →
    ∃ choice : Law (Finset (Fin n) × Bool),
      ∀ x, (addNoise (rho d) x).map f = choice.map fun (S, negate) => parity S x ^^ negate

/-- **The least amount of noise that works**: 1/(11d²) ≤ ρ*_d ≤ 2^(1/d) - 1. -/
def RadiusBounds : Prop :=
  ∀ d : ℕ, 2 ≤ d → rho d ≤ booleanRadius d ∧ booleanRadius d ≤ (2 : ℝ) ^ (1 / (d : ℝ)) - 1

/-- **Two forms of the open conjecture are equivalent**: ρ*_d = Ω(1/d), and L_{1,k} ≤ O(d)^k. -/
def ConjecturesEquivalent : Prop :=
  (∃ c > (0 : ℝ), ∀ d : ℕ, 2 ≤ d → c / d ≤ booleanRadius d) ↔
    ∃ C > (0 : ℝ), ∀ (n d : ℕ) (f : (Fin n → Bool) → Bool), 2 ≤ d → HasDegree (ZMod 2) f d →
      ∀ k, Cube.levelL1 (plusMinus f) k ≤ (C * d) ^ k

/-! ## Circuits -/

/-- **Theorem 1.2.** The Fourier growth of an AC⁰[p] circuit of size `s` and depth `h`. -/
def CircuitGrowth : Prop :=
  ∀ (p n s h : ℕ) (f : (Fin n → Bool) → Bool), p.Prime → 1 ≤ h → max n 4 ≤ s → InSizeDepth (.andOrMod p) f s h →
    ∀ k, 1 ≤ k → Cube.levelL1 (zeroOne f) k ≤ (25 * (p : ℝ) ^ 2 * logb 2 s) ^ (2 * h * k)

/-! ## Pseudorandom generators -/

/-- **Corollary 6.4.** Small bias plus noise fools polynomials, with a relative error. -/
def SmallBiasPlusNoise : Prop :=
  ∀ (K : Type) [Field K] (n d : ℕ) (f : (Fin n → Bool) → Bool), 2 ≤ d → HasDegree K f d →
    ∀ (ε : ℝ) (X : Law (Fin n → Bool)), 0 ≤ ε → IsBiased ε X →
      Fools (X.bind (addNoise (rho d))) f (ε * (unif (Fin n → Bool)).ex (zeroOne f))

/-- **A generator for polynomials** (Section 6.2). One explicit generator fools the Boolean functions of degree `d`
over all fields, with error ε = 2^(-m) and seed length O(d⁴ log(n/ε) (log log n + log(d/ε))). -/
def GeneratorForPolynomials : Prop :=
  ∃ (G : Generator) (C : ℝ), ∀ n d m : ℕ, 2 ≤ n → 2 ≤ d → 1 ≤ m →
    G.seedLength n d m ≤ C * (d : ℝ) ^ 4 * (logb 2 n + m) * (logb 2 (logb 2 n) + logb 2 d + m) ∧
    ∀ (K : Type) [Field K] (f : (Fin n → Bool) → Bool), HasDegree K f d → Fools (G.outputLaw n d m) f (1 / 2 ^ m)

/-- **A generator for circuits** (Section 6.2). One explicit generator fools the AC⁰[p] circuits of size `s` and depth
`h`, with error ε = 2^(-m) and seed length O(b² log(n/ε) (log log n + log(b/ε))), for any integer
b ≥ (25p² log s)^(2h). -/
def GeneratorForCircuits : Prop :=
  ∃ (G : Generator) (C : ℝ), ∀ n b m : ℕ, 2 ≤ n → 1 ≤ b → 1 ≤ m →
    G.seedLength n b m ≤ C * (b : ℝ) ^ 2 * (logb 2 n + m) * (logb 2 (logb 2 n) + logb 2 b + m) ∧
    ∀ (p s h : ℕ) (f : (Fin n → Bool) → Bool), p.Prime → 1 ≤ h → max n 4 ≤ s → InSizeDepth (.andOrMod p) f s h →
      (25 * (p : ℝ) ^ 2 * logb 2 s) ^ (2 * h) ≤ b → Fools (G.outputLaw n b m) f (1 / 2 ^ m)

/-- **A polylogarithmic seed** (Section 1). For constant `p` and `h`, an explicit generator fools the circuits of size
s = 2^t with a seed length that is polynomial in t + m = log(s/ε). Its time is polynomial in `n` and log(s/ε). -/
def PolylogarithmicSeed : Prop :=
  ∀ p h : ℕ, p.Prime → 1 ≤ h → ∃ (G : Generator) (C : ℝ) (e : ℕ), ∀ n t m : ℕ, 2 ≤ n → max n 4 ≤ 2 ^ t → 1 ≤ m →
    G.seedLength n t m ≤ C * (t + m : ℝ) ^ e ∧
    ∀ f : (Fin n → Bool) → Bool, InSizeDepth (.andOrMod p) f (2 ^ t) h → Fools (G.outputLaw n t m) f (1 / 2 ^ m)

/-! ## Quantum algorithms

*Forrelation* has two strings, whose forrelation is promised to be at least 3/5 or at most 1/100 in absolute value. Its
*ℓ-fold* variant has ℓ strings, and the thresholds are 2^(-5ℓ) and half of that. -/

/-- **The circuits cannot solve Forrelation** (Section 6.3). An AC⁰[p] circuit of depth `h` for it, on n = 2·2^m bits,
has size exp(Ω(n^(1/(8h)))). This is the exponent that Theorem 1.2 gives. The paper also cites the larger
1/(6h) - o(1) from note 000148 on Forrelation. -/
def ForrelationHardForCircuits : Prop :=
  ∀ p h : ℕ, p.Prime → 1 ≤ h → ∃ c > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ (f : (Position 2 m → Bool) → Bool) (s : ℕ),
    SolvesForrelation (3 / 5) (1 / 100) f → InSizeDepth (.andOrMod p) f s h →
      exp (c * (2 * 2 ^ m : ℝ) ^ (1 / (8 * h) : ℝ)) ≤ s

/-- **Forrelation is easy for quantum computers.** One algorithm solves it on strings of length 2^m, with a constant
number of queries and in time polynomial in `m`. -/
def ForrelationEasyForQuantum : Prop :=
  ∃ (A : QuantumAlgorithm 2) (q : ℕ), A.IsPolyTime ∧ (∀ m, queries A m ≤ q) ∧
    QuantumSolvesForrelation (3 / 5) (1 / 100) A

/-- **More strings raise the exponent** (Section 6.3). An AC⁰[p] circuit of depth `h` for ℓ-fold Forrelation, on
n = ℓ 2^m bits, has size exp(Ω(n^((1 - 1/ℓ)/(4h)))). -/
def MultifoldHardForCircuits : Prop :=
  ∀ p h ℓ : ℕ, p.Prime → 1 ≤ h → 2 ≤ ℓ → ∃ c > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ (f : (Position ℓ m → Bool) → Bool) (s : ℕ),
    SolvesForrelation (1 / 2 ^ (5 * ℓ)) (1 / 2 ^ (5 * ℓ) / 2) f → InSizeDepth (.andOrMod p) f s h →
      exp (c * (ℓ * 2 ^ m : ℝ) ^ ((1 - 1 / ℓ) / (4 * h) : ℝ)) ≤ s

/-- **ℓ-fold Forrelation is easy for quantum computers** in the same sense, for each constant ℓ. Section 6.3 mentions
only the queries. -/
def MultifoldEasyForQuantum : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ → ∃ (A : QuantumAlgorithm ℓ) (q : ℕ), A.IsPolyTime ∧ (∀ m, queries A m ≤ q) ∧
    QuantumSolvesForrelation (1 / 2 ^ (5 * ℓ)) (1 / 2 ^ (5 * ℓ) / 2) A

/-! ## Two theorems that the paper quotes

They turn Fourier growth into generators and into lower bounds. They are proved here too. -/

/-- **Chattopadhyay, Hatami, Hosseini and Lovett.** One explicit generator, with seed length
O(b² log(n/ε) (log log n + log(b/ε))), fools every function all of whose restrictions have L_{1,k} ≤ b^k. The
paper quotes this for the bound a·b^k; this is the case a = 1, and a constant `a` can be absorbed into `b`. -/
def GeneratorFromGrowth : Prop :=
  ∃ (G : Generator) (C : ℝ), ∀ n b m : ℕ, 2 ≤ n → 1 ≤ b → 1 ≤ m →
    G.seedLength n b m ≤ C * (b : ℝ) ^ 2 * (logb 2 n + m) * (logb 2 (logb 2 n) + logb 2 b + m) ∧
    ∀ f : (Fin n → Bool) → Bool, (∀ fixed k, Cube.levelL1 (plusMinus (restrict f fixed)) k ≤ (b : ℝ) ^ k) →
      Fools (G.outputLaw n b m) f (1 / 2 ^ m)

/-- **Bansal and Sinha.** If a function of n = ℓ 2^m bits solves ℓ-fold Forrelation and all its restrictions have
L_{1,ℓ} ≤ b^ℓ, then b = Ω(n^((1 - 1/ℓ)/2)). The paper quotes this with a hypothesis on more levels. -/
def ForrelationNeedsGrowth : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ → ∃ c > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ (f : (Position ℓ m → Bool) → Bool) (b : ℝ), 0 ≤ b →
    SolvesForrelation (1 / 2 ^ (5 * ℓ)) (1 / 2 ^ (5 * ℓ) / 2) f →
    (∀ fixed, Cube.levelL1 (plusMinus (restrict f fixed)) ℓ ≤ b ^ ℓ) →
      c * (ℓ * 2 ^ m : ℝ) ^ ((1 - 1 / ℓ) / 2 : ℝ) ≤ b

end FourierGrowth
