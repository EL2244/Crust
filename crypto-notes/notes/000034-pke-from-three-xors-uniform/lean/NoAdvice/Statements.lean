import NoAdvice.Definitions

/-! # The theorems

In the assumptions and in the conclusions, every attacker is an algorithm without advice. -/

namespace NoAdvice.Paper
open Complexity Cryptography

/-- **Theorem 1.1, the main theorem.** Take any predicate and at least n^(1 + ε) outputs, with or without repeated
positions. If Goldreich's function is even weakly one-way for polynomial-time algorithms, then there is public-key
encryption that resists their chosen-ciphertext attacks, and obfuscation for circuits with logarithmically many inputs.
If it is one-way for some subexponential time, then there is indistinguishability obfuscation for all circuits. -/
def MainTheorem : Prop :=
  ∀ k (P : Str k → F2) distinct m c, PolynomialStretch m → GivesPublicKeys (HardToInvert P distinct m c)

/-- **Theorem 6.1 for noisy predicates.** Let an output be 1 with a rational probability `P z` that really depends on
the key bits z. Then the search form suffices, and so does the decision form. (The paper allows the attacker a success
even closer to 1 than 1 - 1/n^c.) -/
def NoisyPredicates : Prop :=
  ∀ k (P : Str k → ℚ) distinct m c, (∀ z, P z ∈ Set.Icc 0 1) → (∃ z z', P z ≠ P z') → PolynomialStretch m →
    GivesPublicKeys (KeyHidden (fun _ z => bernoulliBit (P z)) distinct m c) ∧
      ∀ p ∈ Set.Icc (0 : ℚ) 1, GivesPublicKeys (OutputsHidden (fun _ z => bernoulliBit (P z)) p distinct m c)

/-- **Theorem 6.1 for noisy outputs.** Flip the outputs of any predicate that is not constant, at any real rates that
stay away from 1/2. The rates may tend to 0, and nobody has to be able to compute them. Here the decision form compares
with fair bits, so it can hold only if P is balanced. -/
def NoisyOutputs : Prop :=
  ∀ k (P : Str k → F2) (η : ℕ → ℝ) distinct m c, (∃ z z', P z ≠ P z') →
    (∃ μ < (1 / 2 : ℝ), ∀ n, η n ∈ Set.Icc 0 μ) → PolynomialStretch m →
    GivesPublicKeys (KeyHidden (fun n => flipped P (η n)) distinct m c) ∧
      GivesPublicKeys (OutputsHidden (fun n => flipped P (η n)) (1 / 2) distinct m c)

/-- **Sparse LPN,** with k variables in each equation, is a special case. -/
def SparseLpn : Prop :=
  ∀ k (η : ℕ → ℝ) distinct m c, 0 < k → (∃ μ < (1 / 2 : ℝ), ∀ n, η n ∈ Set.Icc 0 μ) → PolynomialStretch m →
    GivesPublicKeys (KeyHidden (k := k) (fun n => noisyXor (η n)) distinct m c) ∧
      GivesPublicKeys (OutputsHidden (k := k) (fun n => noisyXor (η n)) (1 / 2) distinct m c)

/-- **Theorem 6.2(b): standard LPN** at an inverse-polynomial noise rate, with a fixed polynomial number of equations.
The rate is a fraction, at most 1/n, that a polynomial-time machine writes in unary (the paper allows binary). So it can
be any rational negative power of the dimension n^q. The assumption is of interest for q ≥ 2. -/
def StandardLpn : Prop :=
  ∀ q, 0 < q → ∃ C, ∀ a b : ℕ → ℕ, PolyTime a → PolyTime b → (∀ n, 0 < n → 0 < b n ∧ a n * n ≤ b n) →
    GivesPublicKeys (LpnHard q C fun n => a n / b n)

end NoAdvice.Paper
