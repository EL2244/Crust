import PlantedXor.Definitions
import Shared.Probability.Fourier.Definitions

/-!
# Public-key encryption from planted XOR: the statements

The paper gives formulas for its constants. Its exponents are tiny, and its "large enough" sizes are enormous. Here the
constants are only shown to exist.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Matrix Asymptotics

/-! ## The main theorem -/

/-- The scheme with `n × n` matrices can be run with fair coins. Its secrets are exponentially close to the paper's, its
three algorithms take polynomial time, and it never errs. -/
structure Runs {J : ℕ → ℕ} (t r : ℕ → ℕ) (secret : ∀ n, Law (Str (J n))) : Prop where
  secrets : ∀ n, t n ≤ J n ∧ Close (1 / 2 ^ n) (secret n) (fixedWeight (J n) (t n))
  efficient : Encryption.IsEfficient fun n => scheme n (r n) (secret n)
  correct : ∀ n > 0, (scheme n (r n) (secret n)).Correct 0

/-- **Theorem 1.1.** For every `δ` there are an `α` and parameters for which the scheme runs and has the following
property. If it is hard to find some number `k ≤ M ^ α` of summands among `M` strings of `M ^ δ` bits, then the scheme is
secure against chosen-plaintext attacks. -/
def GivesEncryption : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ α : ℝ, 0 < α ∧ ∃ (J t r : ℕ → ℕ) (secret : ∀ n, Law (Str (J n))), Runs t r secret ∧
    ∀ k : ℕ → ℕ, (∀ᶠ M in atTop, k M ≤ (M : ℝ) ^ α) → (Polynomially fun M => SearchHard ⌊(M : ℝ) ^ δ⌋₊ M (k M)) →
      Polynomially fun n => (scheme n (r n) (secret n)).CPA

/-! ## The idea behind it (Section 3) -/

/-- The matrix `F π` is the polynomial of degree at most `k` in the bits of `π` whose coefficients are the matrices `Φ I`,
up to an error of relative rank at most `ε`. -/
def NearlyPolynomial {p : ℕ} {ι : Type} [Fintype ι] (F : Str p → Matrix ι ι F2) (Φ : Finset (Fin p) → Matrix ι ι F2)
    (k : ℕ) (ε : ℝ) : Prop :=
  ∀ π : Str p, (F π - ∑ I : Finset (Fin p) with I.card ≤ k, (∏ i ∈ I, π i) • Φ I).rank ≤ ε * Fintype.card ι

/-- The permutation matrix of the shift `u ↦ u + π` on strings of `p` bits. It takes a function `g u` to `g (u + π)`. -/
def shiftMatrix (p : ℕ) (π : Str p) : Matrix (Str p) (Str p) F2 := (Equiv.addRight π).permMatrix F2

/-- The derivative with respect to the bits in `I`. It takes `g u` to the sum of `g (u + v)` over the strings `v` that
vanish outside `I`. -/
def derivativeMatrix (p : ℕ) (I : Finset (Fin p)) : Matrix (Str p) (Str p) F2 :=
  ∑ v : Str p with ∀ i ∉ I, v i = 0, shiftMatrix p v

/-- **A shift has low degree, up to low rank.** Taylor's formula may be stopped after `k` derivatives. This is the argument
of Croot, Lev and Pach. -/
def ShiftHasLowDegree : Prop :=
  ∀ p k : ℕ, NearlyPolynomial (shiftMatrix p) (derivativeMatrix p) k (2 * Real.exp (-(k : ℝ) ^ 2 / (2 * p)))

/-- The paper's example. Up to an error of 4% of full rank, a shift of 100 bits has degree 20, although fewer than a
billionth of all monomials have so low a degree. -/
def ShiftOnHundredBits : Prop :=
  NearlyPolynomial (shiftMatrix 100) (derivativeMatrix 100) 20 (4 / 100) ∧
    Nat.card {I : Finset (Fin 100) // I.card ≤ 20} * 10 ^ 9 < 2 ^ 100

open scoped Kronecker in
/-- **A lookup has low degree, up to low rank** (Lemma 11.2(b)). The table `f` is arbitrary, and for `m = 1` it is a table
of bits. The coefficients are a fixed linear function `Φ` of the table. The address is cut into `h` pieces of `b` bits,
where `b` can be as small as `log p`. -/
def LookupHasLowDegree : Prop :=
  ∀ p h b k m : ℕ, p = h * b → h ≤ 2 ^ b →
    ∃ Φ : (Str p → Square m) →ₗ[F2] Finset (Fin p) → Matrix (Fin m × Fin (4 ^ p)) (Fin m × Fin (4 ^ p)) F2, ∀ f,
      NearlyPolynomial (fun π => f π ⊗ₖ (1 : Square (4 ^ p))) (Φ f) (2 * k)
        (4 ^ (b + 1) * Real.exp (-(k : ℝ) ^ 2 / (2 * p)))

/-! ## Noisy sums, the scheme and MinRank (Section 10) -/

/-- The sizes that the theorems cover, for `n × n` matrices: an array of side `J`, secrets of weight `t`, and noise of
inner dimension `r`. The paper's `J` is `n ^ (δ / 33)`, rounded down by a factor of at most about two. One small `γ` serves
for several of its exponents. The range leaves room for the condition `(4 t + 2) r < n` of correctness. -/
structure InRange (δ γ : ℝ) (n J t r : ℕ) : Prop where
  side : (n : ℝ) ^ (δ / 34) ≤ J ∧ J ≤ (n : ℝ) ^ (δ / 33)
  weight : t ≤ (n : ℝ) ^ (γ / 2)
  rank : (n : ℝ) ^ (1 - γ) ≤ r ∧ r ≤ n

/-- The scheme is perfectly correct if the noise that remains at decryption has rank below `n / 2` (Theorem 10.2). -/
def NeverErrs : Prop :=
  ∀ n J t r : ℕ, t ≤ J → (4 * t + 2) * r < n → (scheme n r (fixedWeight J t)).Correct 0

/-- It runs in polynomial time at all such sizes that can be computed (Theorem 10.2). -/
def RunsInPolynomialTime : Prop :=
  ∀ J t r : ℕ → ℕ, PolyTime J → PolyTime t → PolyTime r → (∀ n, t n ≤ J n) → (∀ n > 0, (4 * t n + 2) * r n < n) →
    ∃ secret : ∀ n, Law (Str (J n)), Runs t r secret

/-- The conclusions of Theorems 10.1, 10.2 and 10.3, for circuits of size `S` and the advantage `ε`. -/
structure LooksUniform (n J t r S : ℕ) (ε : ℝ) : Prop where
  noisyRows : Pseudorandom (noisyRows n J (J + 1) t r) S ε
  keyAndCiphertext : ∀ μ, Pseudorandom ((scheme n r (fixedWeight J t)).view fun _ => μ) S ε
  minRank : ∀ K, J ≤ K → K ≤ n ^ 2 → Pseudorandom (minRank n K r) S ε

/-- **Theorems 10.1 to 10.3,** with concrete bounds. Let planted XOR be hard for circuits of size `S` at the lengths from
`n ^ (γ / 2)` to `n ^ (δ / 2)`, each time with at most `t` summands. The reduction loses a polynomial that depends
only on `δ`, and `S` may be subexponential. -/
def ConcreteSecurity : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ (γ : ℝ) (C : ℕ), 0 < γ ∧ γ < δ / 34 ∧ ∀ᶠ n : ℕ in atTop, ∀ J t r S : ℕ,
    InRange δ γ n J t r → n ^ C < S → S ≤ (2 : ℝ) ^ (n : ℝ) ^ (γ / 2) →
    (∀ w : ℕ, (n : ℝ) ^ (γ / 2) ≤ 2 ^ w → 2 ^ w ≤ (n : ℝ) ^ (δ / 2) →
      ∃ t' ≤ t, DecisionHard (2 ^ w) (tableSize δ w) t' S (1 / S)) →
    LooksUniform n J t r (S - n ^ C) (n ^ C / S)

/-- The remark after Theorem 10.3. In the usual form of MinRank the noise is a uniform matrix of rank at most `r`. A noise
matrix in our sense is close to that, if `r` is well below `n`. The paper takes `r ≤ n / 2`. -/
def NoiseIsNearlyUniform : Prop := ∀ n r : ℕ, Close (2 * 2 ^ r / 2 ^ n) (noise n r) ((unif (Square n)).cond (·.rank ≤ r))

/-- **Corollary 10.4(a).** The same three laws look uniform to circuits of size `n ^ k`, if the assumption holds for one
exponent that is proportional to `k + 1`. So under the whole assumption they look uniform to all circuits of polynomial
size. -/
def PolynomialSecurity : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ (α γ : ℝ) (A : ℕ), 0 < α ∧ α < δ / 2 ∧ 0 < γ ∧ γ < δ / 34 ∧
    ∀ k : ℕ, AssumptionAt δ α (A * (k + 1)) → AtSize (· ^ k) fun n S ε =>
      ∀ J t r : ℕ, InRange δ γ n J t r → (n : ℝ) ^ (γ / 4) ≤ t → LooksUniform n J t r S ε

/-- **Corollary 10.5.** They look uniform with probabilistic polynomial time in the hypothesis and in the conclusion. The
sizes need not be computable. -/
def UniformSecurity : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ α γ : ℝ, 0 < α ∧ α < δ / 2 ∧ 0 < γ ∧ γ < δ / 34 ∧ (UniformAssumption δ α →
    ∀ J t r : ℕ → ℕ, (∀ᶠ n in atTop, InRange δ γ n (J n) (t n) (r n) ∧ (n : ℝ) ^ (γ / 4) ≤ t n) →
      UniformlyIndistinguishable (fun n => noisyRows n (J n) (J n + 1) (t n) (r n)) (fun _ => unif _) ∧
      (∀ μ, UniformlyIndistinguishable (fun n => (scheme n (r n) (fixedWeight (J n) (t n))).view fun _ => μ)
        fun _ => unif _) ∧
      ∀ K : ℕ → ℕ, (∀ᶠ n in atTop, J n ≤ K n ∧ K n ≤ n ^ 2) →
        UniformlyIndistinguishable (fun n => minRank n (K n) (r n)) fun _ => unif _)

/-- **Corollaries 10.4(b) and 10.5(a):** Theorem 1.1 from the decision problem, against either kind of attacker, for a
scheme with sizes in the range. -/
def ChosenPlaintextSecurity : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ α γ : ℝ, 0 < α ∧ α < δ / 2 ∧ 0 < γ ∧ γ < δ / 34 ∧
    ∃ (J t r : ℕ → ℕ) (secret : ∀ n, Law (Str (J n))),
      let E n := scheme n (r n) (secret n)
      Runs t r secret ∧ (∀ᶠ n in atTop, InRange δ γ n (J n) (t n) (r n)) ∧
        (Assumption δ α → Polynomially fun n => (E n).CPA) ∧ (UniformAssumption δ α →
          UniformlyIndistinguishable (fun n => (E n).view fun _ => 0) (fun n => (E n).view fun _ => 1) ∧
            ∀ μ, UniformlyIndistinguishable (fun n => (E n).view fun _ => μ) fun _ => unif _)

/-- **Corollary 10.6.** There is also a scheme that is secure against chosen ciphertexts, for either kind of attacker.
Its messages have `n` bits. It never errs, which is more than the paper claims. -/
def ChosenCiphertextSecurity : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ α : ℝ, 0 < α ∧ α < δ / 2 ∧
    ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) (Str n) (Str (c n))),
      Encryption.IsEfficient E ∧ (∀ n, (E n).Correct 0) ∧
        (Assumption δ α → Polynomially fun n => (E n).CCA) ∧ (UniformAssumption δ α → UniformlyCCA E)

/-! ## Other forms of the assumption (Section 9) -/

/-- **Lemma 9.3(c).** Telling the XOR from a random string is as hard as finding its summands, up to a polynomial. -/
def SearchToDecision : Prop :=
  ∃ C : ℕ, ∀ L M t S k : ℕ, 2 ≤ M → t ≤ M → 1 ≤ k →
    SearchHard L M t ((S + L * M) * (M * k) ^ C) (1 / (M * k : ℝ) ^ C) → DecisionHard L M t S (1 / k)

/-- **Corollary 9.4** and the remark after it: four statements that imply the assumption about circuits, and one that
implies the assumption about algorithms. -/
structure Suffice (δ α : ℝ) : Prop where
  /-- (i) It is hard to detect about `log M` strings that sum to zero. -/
  logarithmic : ∀ (δ' : ℝ) (t : ℕ → ℕ), δ ≤ δ' → (fun M => (t M : ℝ)) =Θ[atTop] (fun M => Real.log M) →
    (Polynomially fun M => Pseudorandom (zeroSum ⌊2 * (M : ℝ) ^ δ'⌋₊ M (t M))) → Assumption δ α
  /-- (ii) Each polynomial bound is defeated by some constant number of strings that sum to zero. -/
  constant : (∀ j : ℕ, ∃ k ≥ 1, AtSize (· ^ j) fun M => Pseudorandom (zeroSum ⌊(M : ℝ) ^ δ⌋₊ M k)) → Assumption δ α
  /-- (iii) The search problem is hard. -/
  search : ∀ t : ℕ → ℕ, (∀ᶠ M in atTop, t M ≤ (M : ℝ) ^ α) →
    (Polynomially fun M => SearchHard ⌊(M : ℝ) ^ δ⌋₊ M (t M)) → Assumption δ α
  /-- (iv) It is hard to detect few errors in a random code of rate 1/2. -/
  rateOneHalf : ∀ t : ℕ → ℕ, (∀ᶠ L in atTop, t L ≤ (L : ℝ) ^ (α / δ)) →
    (Polynomially fun L => DecisionHard L (2 * L) (t L)) → Assumption δ α
  /-- The assumption of Christ and Gunn is (i) for attackers without advice. Here `δ` is rational. -/
  christGunn : ∀ δ' : ℝ, δ ≤ δ' → δ' < 1 → (∃ x : ℚ, δ = x) →
    UniformlyIndistinguishable (fun M => zeroSum ⌊2 * (M : ℝ) ^ δ'⌋₊ M (Nat.clog 2 M)) (fun _ => unif _) →
    UniformAssumption δ α

/-- These conditions suffice however small `α` is. So they can be combined with the theorems above, at the `α` that
those provide. -/
def SufficientConditions : Prop := ∀ δ α : ℝ, 0 < α → α < δ / 2 → δ < 1 → Suffice δ α

/-- In particular, **the planted XOR assumption of Christ and Gunn gives public-key encryption by itself,** even against
chosen ciphertexts. -/
def ChristGunnSuffices : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    UniformlyIndistinguishable (fun M => zeroSum ⌊2 * (M : ℝ) ^ δ⌋₊ M (Nat.clog 2 M)) (fun _ => unif _) →
    ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) (Str n) (Str (c n))),
      Encryption.IsEfficient E ∧ (∀ n, (E n).Correct 0) ∧ UniformlyCCA E

/-- **Lemma 9.5.** For almost every table, every linear test of the XOR has a bias that is exponentially small in `t`.
This is evidence for the assumption, and is not used in the proofs. -/
def ResistsLinearTests : Prop :=
  ∀ L M t : ℕ, t ≤ L → t ≤ M →
    ((unif (Matrix (Fin L) (Fin M) F2)).pr fun H =>
      ¬((fixedWeight M t).map (H *ᵥ ·)).SmallBias ((40 * L / M : ℝ) ^ (t / 2 : ℝ))) ≤ 2 / 2 ^ L

end PlantedXor
