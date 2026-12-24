import OwnKey.Definitions
import Shared.Probability.Measure.Definitions

/-! # Are the assumptions true?

Sections 10 and 11 of the paper: ideal primitives are secure, and there are two attacks if P is inversion in a finite
field. The main theorems depend on nothing in this file. It uses a few more notions of the shared library:

* `bothWays π` is the oracle for a permutation and its inverse. `idealPermutation` draws one such oracle, and
  `idealCipher` draws one for every key.
* `HasOracleCirc D S` says that a circuit of S gates, some of which query the oracle O, computes `D O`.
* A `QueryAlg` is an adaptive strategy with no bound on its time. `D.CostsAtMost price q` bounds the total price of the
  queries in every run.
* `μ.toMeasure` is the distribution μ as a measure. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Filter MeasureTheory
open Module (Basis)
open ProbabilityTheory (HasLaw)

variable {m n : ℕ}

/-! ## An ideal cipher -/

/-- A cipher as an oracle. The query (k, true, x) encrypts x under k, and (k, false, y) decrypts y. -/
abbrev CipherOracle (m n : ℕ) : Type := Key m n × Bool × Str n → Str n

/-- The game of `CircularSecure`, for adversaries that may depend on the cipher and whose circuit has gates for it and
for its inverse under any key. Such a gate returns a block, which takes n oracle gates of the shared library. So we
allow S·n gates where the paper allows S. As before, the messages to be encrypted are listed in advance. -/
def CircularSecureWithGates (O : CipherOracle m n) (Z : ℕ) (ε : ℝ) : Prop :=
  let E (k : Key m n) (x : Str n) := O (k, true, x)
  ∀ (q : ℕ) (Q : Fin q → Query m n) (S : ℕ), ∑ i, (Q i).size + S ≤ Z →
    ∀ D : CipherOracle m n → Answers Q → F2, HasOracleCirc D (S * n) →
      |(realAnswers E Q).pr (D O · = 1) - (idealAnswers E Q).pr (D O · = 1)| ≤ ε

/-- **An ideal cipher is circular secure.** Let a key have m blocks, where 1 ≤ m ≤ poly(n). For large n, all but a
fraction 2^-n of all ciphers leave every adversary of size 2^(n/7) an advantage of at most 2^(-n/7). -/
def Statements.IdealCipherIsCircularSecure : Prop :=
  ∀ m : ℕ → ℕ, Shared.PolyBounded m → (∀ᶠ n in atTop, 0 < m n) →
    ∀ᶠ n : ℕ in atTop, ((idealCipher (Key (m n) n) (Str n)).pr fun O =>
      ¬CircularSecureWithGates O ⌊(2 : ℝ) ^ (n / 7 : ℝ)⌋₊ (2 ^ (-n / 7 : ℝ))) ≤ 1 / 2 ^ n

/-- **Proposition 10.1.** Draw an ideal cipher for each n, independently or not. With probability 1, these ciphers have
that security for all large n. (The hypothesis on their laws makes `Pr` a probability measure.) -/
def Statements.IdealCipherIsAlmostSurelyCircularSecure : Prop :=
  ∀ m : ℕ → ℕ, Shared.PolyBounded m → (∀ᶠ n in atTop, 0 < m n) →
  ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) (O : (n : ℕ) → Ω → CipherOracle (m n) n),
    (∀ n, HasLaw (O n) (idealCipher (Key (m n) n) (Str n)).toMeasure Pr) →
    ∀ᵐ ω ∂Pr, ∀ᶠ n : ℕ in atTop, CircularSecureWithGates (O n ω) ⌊(2 : ℝ) ^ (n / 7 : ℝ)⌋₊ (2 ^ (-n / 7 : ℝ))

/-! ## An ideal permutation -/

/-- The mixed cipher as an oracle that encrypts and decrypts. -/
def mixedCipherOracle (P : Equiv.Perm (Str n)) (key : Str n × Str n) : Bool × Str n → Str n
  | (true, x) => mixedCipher P key x
  | (false, y) => P.symm (y ⊟ₙ key.2) + key.1

/-- **Proposition 10.2.** Let an unbounded adversary make q adaptive queries to the cipher or its inverse (`inl`), and p
to a uniform permutation P or its inverse (`inr`). It tells the mixed cipher from an independent uniform permutation
with advantage at most 2pq/2^n. -/
def Statements.MixedCipherWithIdealPermutation : Prop :=
  ∀ (n p q : ℕ) (D : QueryAlg (Bool × Str n ⊕ Bool × Str n) (Str n) Bool),
    D.CostsAtMost (Sum.elim 1 0) q → D.CostsAtMost (Sum.elim 0 1) p →
    D.advantage
      (do let P ← unif _; let key ← unif _; return Sum.elim (mixedCipherOracle P key) (bothWays P))
      (do let P ← unif _; let π ← unif _; return Sum.elim (bothWays π) (bothWays P)) ≤ 2 * p * q / 2 ^ n

/-- One oracle for a cipher and for P, each in both directions. The query (true, q) goes to the cipher, and (false, q)
goes to P. -/
def cipherAndPermutation (cipher P : Bool × Str n → Str n) (q : Bool × Bool × Str n) : Str n :=
  if q.1 then cipher q.2 else P q.2

/-- The same game for circuits, which may depend on P and have gates for the cipher, for P and for their inverses. As
above, we allow Z·n gates where the paper allows Z. -/
def MixedCipherIsSecureWithGates (P : Equiv.Perm (Str n)) (Z : ℕ) (ε : ℝ) : Prop :=
  OracleIndist (Z * n) ε (law fun key => cipherAndPermutation (mixedCipherOracle P key) (bothWays P))
    (law fun π => cipherAndPermutation (bothWays π) (bothWays P))

/-- **The end of Section 10.** Draw a uniform P for each n, independently or not. With probability 1, for all large n,
every such circuit of size 2^(n/8) has advantage at most 2^(-n/8). -/
def Statements.MixedCipherResistsCircuitsThatDependOnP : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) (P : (n : ℕ) → Ω → Equiv.Perm (Str n)),
    (∀ n, HasLaw (fun ω => bothWays (P n ω)) (idealPermutation (Str n)).toMeasure Pr) →
    ∀ᵐ ω ∂Pr, ∀ᶠ n : ℕ in atTop, MixedCipherIsSecureWithGates (P n ω) ⌊(2 : ℝ) ^ (n / 8 : ℝ)⌋₊ (2 ^ (-n / 8 : ℝ))

/-! ## The assumed kinds of security are possible -/

/-- This tests the definitions, and is not in the paper. If E, H and P may have any size and depth, then they can have
the security that the theorems assume, at every exponent below 1. The attackers here have no gates for E, H or P. -/
def Statements.AssumptionsHoldWithoutEfficiency : Prop := ∀ s < 1, ∀ᶠ n in atTop,
  (∃ E : Key 1 n → Str n → Str n, CircularSecure E (subexponential s n) (1 / 3)) ∧
  (∃ H : Str n → Str n, CircularCorrelationRobust H (subexponential s n)) ∧
  ∃ P : Equiv.Perm (Str n), MixedCipherIsPseudorandom P (subexponential s n) ∧ KeyRecoveryIsHard P (subexponential s n)

/-- The game of `CircularCorrelationRobust`, for circuits of Z·n gates that may depend on H and have gates for it. -/
def CircularCorrelationRobustWithGates (H : Str n → Str n) (Z : ℕ) : Prop :=
  ∀ q ≤ Z, ∀ (x : Fin q → Str n) (b : Fin q → F2), Function.Injective x →
    ∀ D : (Str n → Str n) → (Fin q → Str n) → F2, HasOracleCirc D (Z * n) →
      |(law fun (k : Str n) i => H (x i + k) + b i • k).pr (D H · = 1) - (unif _).pr (D H · = 1)| ≤ 1 / Z

/-- This is another test. For large n, all but a fraction 2^-n of all functions H are robust in that game, with
Z = 2^(n/8). -/
def Statements.RandomFunctionIsRobust : Prop := ∀ᶠ n : ℕ in atTop, ((unif (Str n → Str n)).pr fun H =>
  ¬CircularCorrelationRobustWithGates H ⌊(2 : ℝ) ^ (n / 8 : ℝ)⌋₊) ≤ 1 / 2 ^ n

/-! ## Two attacks on inversion -/

/-- Inversion in the field of 2^n elements, with 0 ↦ 0, when blocks are coordinates in some basis. -/
def inversion (basis : Basis (Fin n) F2 (GaloisField 2 n)) (x : Str n) : Str n :=
  basis.equivFun ((basis.equivFun.symm x)⁻¹)

/-- **The first attack of Section 11.** Let n be a power of two and let P be inversion, in any basis. Then a circuit of
polynomial size tells the mixed cipher from a random permutation, with an advantage that tends to 1. -/
def Statements.InversionFailsAtPowersOfTwo : Prop :=
  ∃ c : ℕ, ∀ ε < 1, ∀ᶠ n : ℕ in atTop, n.isPowerOfTwo → ∀ basis : Basis (Fin n) F2 (GaloisField 2 n),
    ¬law (mixedCipher (inversion basis)) ≈[n ^ c, ε] randomPermutation n

/-- **The equations of the second attack.** Let P be inversion in a self-dual basis, which is one in which the trace of
a product is the inner product of the two blocks. For a known pair (xᵢ, yᵢ), the unknowns are the block wᵢ = P(xᵢ ⊕ k)
and the bit oᵢ that says whether wᵢ ⊞ k' overflowed. Two pairs whose plaintexts differ from each other and from k give
an equation that is linear in their unknowns. In `w 0 ⬝ᵥ 1`, the `1` is the block of ones. The paper shows only by
experiment that enough of these equations determine the key. -/
def Statements.InversionIsLinearInSelfDualBasis : Prop :=
  ∀ (n : ℕ) (basis : Basis (Fin n) F2 (GaloisField 2 n)), basis.traceDual = basis →
    ∀ (k k' : Str n) (x : Fin 2 → Str n), x 0 ≠ x 1 → (∀ i, x i ≠ k) →
      let y i := mixedCipher (inversion basis) (k, k') (x i)
      let w i := inversion basis (x i + k)
      let o i : F2 := if num (w i) + num k' < 2 ^ n then 0 else 1
      (w 0 + w 1) ⬝ᵥ inversion basis (x 0 + x 1) =
        (w 0 + w 1) ⬝ᵥ (y 0 ⊟ₙ y 1) + w 0 ⬝ᵥ 1 + o 0 + o 1 + if num (y 0) < num (y 1) then 1 else 0

end OwnKey
