import ModThree.Definitions
import Shared.Complexity.Definitions.CircuitClasses

/-!
# How well can a polynomial modulo 2 count modulo 3? The statements

They are in the order of the paper, and the numbered ones have its constants. `Main.lean` lists their proofs.
"Degree less than `D`" is written as degree at most `D - 1`. The only quotients that are rounded down are those in the
digit `weight x / D` and in the floors of Theorems 5.2 and 6.1.

In Mathlib's words, `dens {x | …}` is the fraction of the inputs with a property, and `ZMod.stdAddChar a` is `ζᵃ`, where
`ζ = e(1 / p)`. The circuits of Section 4 are the shared library's, from `Circuit` and `CircuitClasses`.
-/

noncomputable section

namespace ModThree

open Real Filter Finset
open scoped BigOperators

/-! ## 1. Counting modulo 3 -/

/-- **Theorem 1.1.** A polynomial modulo 2 of degree less than `D` has correlation at most `cosⁿ (π / 3D)` with counting
modulo 3. One of degree at most `D / 2` that counts modulo `D` comes within a factor `π / 2` of this. -/
def CountingModThree : Prop :=
  ∀ n D : ℕ, D.isPowerOfTwo → 2 ≤ D →
    (∀ P : (Fin n → Bool) → ZMod 2, HasCubeDegreeLE P (D - 1) → correlation P (1 / 3) ≤ cos (π / (3 * D)) ^ n) ∧
    cos (π / (3 * D)) ^ n ≤ exp (-(π ^ 2 / 18) * (n / D ^ 2)) ∧
    ∃ P : (Fin n → Bool) → ZMod 2, CountsModulo D P ∧ HasCubeDegreeLE P (D / 2) ∧
      2 / π * cos (π / (3 * D)) ^ n ≤ correlation P (1 / 3)

/-- At every degree, counting modulo a power of two is the best strategy, up to a factor `π / 2`. (The modulus is
bounded, since every symmetric function counts modulo a large enough one.) -/
def CountingIsNearlyOptimal : Prop :=
  ∀ n d : ℕ, ∃ (a : ℕ) (P : (Fin n → Bool) → ZMod 2), 2 ^ a ≤ 2 * d + 1 ∧ CountsModulo (2 ^ a) P ∧
    HasCubeDegreeLE P d ∧ bestCorrelation n d ≤ π / 2 * correlation P (1 / 3)

/-- The best correlation climbs in steps: from one power of two up to the next, it is constant up to a factor `π / 2`. -/
def BestCorrelationClimbsInSteps : Prop :=
  ∀ n d D : ℕ, D.isPowerOfTwo → d < D → D ≤ 2 * d →
    2 / π * cos (π / (3 * D)) ^ n ≤ bestCorrelation n d ∧ bestCorrelation n d ≤ cos (π / (3 * D)) ^ n

/-- It jumps at a power of two `D`, by a factor that is exponential in `n / D²`. -/
def BestCorrelationJumps : Prop :=
  ∀ n D : ℕ, D.isPowerOfTwo → 2 ≤ D →
    2 / π * exp (n / (4 * D ^ 2)) * bestCorrelation n (D - 1) ≤ bestCorrelation n D

/-- For degrees `d` up to `√n`, the best correlation is `exp (-Θ(n / d²))`. -/
def OrderOfBestCorrelation : Prop :=
  ∀ n d : ℕ, 1 ≤ d → d ^ 2 ≤ n →
    exp (-2 * (n / d ^ 2)) ≤ bestCorrelation n d ∧ bestCorrelation n d ≤ exp (-(1 / 8) * (n / d ^ 2))

/-- On a million bits, the best correlation is about `2⁻⁷⁷³` for every degree from 16 to 31. -/
def MillionBits : Prop :=
  ∀ d : ℕ, 16 ≤ d → d ≤ 31 →
    2 ^ (-773.5 : ℝ) ≤ bestCorrelation 1000000 d ∧ bestCorrelation 1000000 d ≤ 2 ^ (-772.5 : ℝ)

/-- When `D` is well below `√n`, a polynomial of degree less than `D` decides whether the weight is `r` modulo 3 hardly
better than the constant guess "no", which is right about two times in three. -/
def NearlyUselessAtLowDegree : Prop :=
  ∀ (n D r : ℕ) (P : (Fin n → Bool) → ZMod 2), D.isPowerOfTwo → 2 ≤ D → HasCubeDegreeLE P (D - 1) →
    (dens {x | P x = bit (weight x ≡ r [MOD 3])} : ℝ) ≤ 2 / 3 + 2 / 3 * cos (π / (3 * D)) ^ n

/-- Nor does its output favour a remainder: it is 1 about equally often with a weight that is `r` modulo 3 and with one
that is `s`. -/
def EquallyOftenOnEachRemainder : Prop :=
  ∀ (n D r s : ℕ) (P : (Fin n → Bool) → ZMod 2), D.isPowerOfTwo → 2 ≤ D → HasCubeDegreeLE P (D - 1) →
    |(dens {x | P x = 1 ∧ weight x ≡ r [MOD 3]} : ℝ) - dens {x | P x = 1 ∧ weight x ≡ s [MOD 3]}| ≤
      4 / 3 * cos (π / (3 * D)) ^ n

/-- When `D` is well above `√n`, counting modulo `D` decides almost perfectly whether the weight is `r` modulo 3. -/
def NearlyPerfectAtHighDegree : Prop :=
  ∀ n D r : ℕ, D.isPowerOfTwo → ∃ P : (Fin n → Bool) → ZMod 2, CountsModulo D P ∧ HasCubeDegreeLE P (D - 1) ∧
    (dens {x | P x ≠ bit (weight x ≡ r [MOD 3])} : ℝ) ≤ 2 * exp (-D ^ 2 / (2 * n))

/-! ## 2. The first digit out of reach -/

/-- Every function of the weight modulo `D` has degree less than `D`. The next binary digit of the weight is `σ_D`. -/
def CountingInBinary : Prop :=
  ∀ n D : ℕ, D.isPowerOfTwo →
    (∀ P : (Fin n → Bool) → ZMod 2, CountsModulo D P → HasCubeDegreeLE P (D - 1)) ∧
    ∀ x : Fin n → Bool, sigma D x = bit (Odd (weight x / D))

/-- **Theorem 2.3.** The least number of inputs on which a polynomial of degree less than `D` differs from `σ_D` is the
number of blue inputs. In particular, its correlation with `σ_D` is at most `D cosⁿ (π / 2D)`. -/
def OneDigit : Prop :=
  ∀ n D : ℕ, D.isPowerOfTwo →
    IsLeast {m | ∃ P : (Fin n → Bool) → ZMod 2, HasCubeDegreeLE P (D - 1) ∧ m = hammingDist P (sigma D)}
      (Nat.card {x : Fin n → Bool // Blue n D (weight x)}) ∧
    ∀ P : (Fin n → Bool) → ZMod 2, HasCubeDegreeLE P (D - 1) →
      |𝔼 x, (-1 : ℝ) ^ (sigma D x + P x).val| ≤ D * cos (π / (2 * D)) ^ n

/-- The least number of mistakes is made by counting modulo `D`, which is wrong exactly on the blue inputs.
(Its degree is less than `D` by `CountingInBinary`.) -/
def CountingErrsOnBlue : Prop :=
  ∀ n D : ℕ, D.isPowerOfTwo →
    ∃ P : (Fin n → Bool) → ZMod 2, CountsModulo D P ∧ ∀ x, P x ≠ sigma D x ↔ Blue n D (weight x)

/-! ## 3. Every frequency -/

/-- **Theorem 3.1.** At a frequency that misses the multiples of `1 / D` by `δ`, a polynomial of degree less than `D` has
correlation at most `cosⁿ (πδ)`. One of degree at most `D / 2` that counts modulo `D` comes within a factor `π / 2`
of this. -/
def EveryFrequency : Prop :=
  ∀ (n D : ℕ) (θ : ℝ), D.isPowerOfTwo → 2 ≤ D →
    (∀ P : (Fin n → Bool) → ZMod 2, HasCubeDegreeLE P (D - 1) → correlation P θ ≤ cos (π * mismatch D θ) ^ n) ∧
    ∃ P : (Fin n → Bool) → ZMod 2, CountsModulo D P ∧ HasCubeDegreeLE P (D / 2) ∧
      2 / π * cos (π * mismatch D θ) ^ n ≤ correlation P θ

/-- At every degree and every frequency, no polynomial beats counting modulo a power of two by more than a factor `π / 2`.
This is the conjecture of Ivanov, Pavlovic and Viola, up to that factor. -/
def SymmetricIsNearlyOptimal : Prop :=
  ∀ (n d : ℕ) (θ : ℝ), ∃ (a : ℕ) (P : (Fin n → Bool) → ZMod 2), 2 ^ a ≤ 2 * d + 1 ∧ CountsModulo (2 ^ a) P ∧
    HasCubeDegreeLE P d ∧ ∀ Q : (Fin n → Bool) → ZMod 2, HasCubeDegreeLE Q d → correlation Q θ ≤ π / 2 * correlation P θ

/-- For the test of a single remainder `r`, the upper bound of Theorem 1.1 holds as well. From `D = 4` on, counting
modulo `D` comes within a factor of about `π`. -/
def OneRemainder : Prop :=
  ∀ n D r : ℕ, D.isPowerOfTwo → 4 ≤ D →
    (∀ P : (Fin n → Bool) → ZMod 2, HasCubeDegreeLE P (D - 1) → testCorrelation P r ≤ cos (π / (3 * D)) ^ n) ∧
    ∃ P : (Fin n → Bool) → ZMod 2, CountsModulo D P ∧ HasCubeDegreeLE P (D / 2) ∧
      1 / π * (cos (π / (3 * D)) ^ n - cos (π / 4) ^ n) ≤ testCorrelation P r

/-- At degree one it need not. If `n` is 3 modulo 6, counting modulo 2 does no better than a constant at testing whether
3 divides the weight, and another polynomial of degree one does exponentially better. -/
def OneRemainderAtDegreeOne : Prop :=
  ∀ n : ℕ, n % 6 = 3 →
    (∀ P : (Fin n → Bool) → ZMod 2, CountsModulo 2 P → testCorrelation P 0 ≤ (1 / 2) ^ n) ∧
    ∃ P : (Fin n → Bool) → ZMod 2, HasCubeDegreeLE P 1 ∧ testCorrelation P 0 = cos (π / 6) ^ (n - 1) / 2

/-! ## 4. Circuits with XOR gates -/

/-- **Corollary 4.1,** for circuits with at most `s` AND, OR and XOR gates of any fan-in, in depth at most `h`, with
free negations. `Nat.clog 2` is `⌈log₂ ·⌉`. -/
def CircuitsWithXor : Prop :=
  ∀ (n s h : ℕ) (C : (Fin n → Bool) → Bool), 1 ≤ s → 1 ≤ h → Complexity.InSizeDepth (.andOrMod 2) C s h →
    correlation (bit ∘ C) (1 / 3) ≤ 4 * exp (-n / (400 * Nat.clog 2 (32 * s) ^ (2 * h - 2)))

/-- Every language in `AC⁰[2]` has correlation `exp (-n / polylog n)` with counting modulo 3. -/
def ConstantDepth : Prop :=
  ∀ L ∈ Complexity.AC0Mod 2, ∃ c : ℕ, ∀ᶠ n : ℕ in atTop,
    correlation (bit ∘ Complexity.atLength L n) (1 / 3) ≤ exp (-n / log n ^ c)

/-! ## 5. Giving a hard function a leading term -/

/-- **Theorem 5.1.** The bits are cut into `k` blocks, of sizes `B i`, and `f i` is a Boolean function of block `i`. If
`Z = P + ∑ cᵢ fᵢ` modulo `p`, where `P` has degree at most `d` and no `cᵢ` is zero, then
`|E ζ^Z| ≤ (p - 1) ∏ (1 - 2 r(fᵢ) (1 - cos (π / p)))`. -/
def SumsOnBlocks : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d k : ℕ) (B : Fin k → ℕ) (f : ∀ i, (Fin (B i) → Bool) → Bool) (c : Fin k → ZMod p)
    (P : ((Σ i, Fin (B i)) → Bool) → ZMod p), (∀ i, c i ≠ 0) → HasCubeDegreeLE P d →
    ‖𝔼 x, ZMod.stdAddChar (P x + ∑ i, c i * bit (f i fun j => x ⟨i, j⟩))‖ ≤
      (p - 1) * ∏ i, (1 - 2 * gain (ZMod p) (d + 1) (f i) * (1 - cos (π / p)))

/-- The XOR of the majorities of `k` blocks, each with an odd number `B` of bits, has correlation at most
`(1.6 (d + 1) / √B)ᵏ` with the polynomials modulo 2 of degree at most `d`. -/
def XorOfMajorities : Prop :=
  ∀ (d k B : ℕ) (P : (Fin k × Fin B → Bool) → ZMod 2), Odd B → HasCubeDegreeLE P d →
    |𝔼 x, (-1 : ℝ) ^ (P x + ∑ i, bit (majority fun j => x (i, j))).val| ≤ (1.6 * (d + 1) / √B) ^ k

/-- **Theorem 5.2.** Polynomials modulo a prime `p` do not correlate with counting modulo `q`, where `q = 3` if `p = 2`
and `q = 2` otherwise. The second claim is for a polynomial whose values are 0 and 1, read as complex numbers. -/
def CorrelationModuloPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ),
    let q : ℝ := if p = 2 then 3 else 2
    let ε : ℝ := p * exp (-(n / (101 * (d + 1) ^ 2) : ℕ) / p ^ 2)
    (∀ P : (Fin n → Bool) → ZMod p, HasCubeDegreeLE P d → ‖𝔼 x, e (weight x / q) * ZMod.stdAddChar (P x)‖ ≤ ε) ∧
    ∀ P : (Fin n → Bool) → Bool, HasCubeDegreeLE (fun x => (bit (P x) : ZMod p)) d →
      ‖𝔼 x, e (weight x / q) * bit (P x)‖ ≤ p * ε / 2

/-- **Proposition 5.3.** If `Q` is a power of an odd prime `p`, some polynomial modulo `p` of degree less than `Q`, with
values 0 and 1, has advantage at least `cosⁿ (π / 2Q) / 2` for parity. This is `2^(-1 - O(n / Q²))`. -/
def AdvantageForParity : Prop :=
  ∀ p a Q n : ℕ, p.Prime → Odd p → 1 ≤ a → Q = p ^ a →
    (∃ P : (Fin n → Bool) → Bool, CountsModulo Q P ∧ HasCubeDegreeLE (fun x => (bit (P x) : ZMod p)) (Q - 1) ∧
      1 / 2 + cos (π / (2 * Q)) ^ n / 2 ≤ (dens {x | P x = parity x} : ℝ)) ∧
    2 ^ (-1 - 4 * n / Q ^ 2 : ℝ) ≤ cos (π / (2 * Q)) ^ n / 2

/-! ## 6. Parity in any characteristic other than 2 -/

/-- **Theorem 6.1.** Over a field in which `2 ≠ 0`, a polynomial of degree at most `d` equals parity with probability
at most `1/2 + 2^(-1 - ⌊n / 16 (d + 1)²⌋)`. -/
def EquallingParity : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (n d : ℕ) (P : (Fin n → Bool) → K), (2 : K) ≠ 0 → HasCubeDegreeLE P d →
    (dens {x | P x = bit (parity x)} : ℝ) ≤ 1 / 2 + (1 / 2) ^ (1 + n / (16 * (d + 1) ^ 2))

/-- **Theorem 6.2.** If `n ≥ 11 d²`, a real polynomial of degree at most `d` equals parity on at most half of the
inputs. -/
def NoRealAdvantage : Prop :=
  ∀ (n d : ℕ) (P : (Fin n → Bool) → ℝ), 1 ≤ d → 11 * d ^ 2 ≤ n → HasCubeDegreeLE P d →
    (dens {x | P x = bit (parity x)} : ℝ) ≤ 1 / 2

end ModThree
