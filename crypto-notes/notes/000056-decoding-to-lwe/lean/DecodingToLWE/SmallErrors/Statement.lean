import DecodingToLWE.Definitions.Attackers
import DecodingToLWE.Definitions.Problems

/-! # LWE with small errors: the statement of Proposition 11.1

This is what the lines achieve. Gaussian errors, other moduli, rounding and encryption are all derived from it. -/

noncomputable section
namespace DecodingToLWE
open Cryptography Filter

/-- `regularLWE` with any law `ψ` of errors. -/
def regularLWEWith {q : ℕ} [NeZero q] (ψ : Law (ZMod q)) (n m w l : ℕ) : NoisyEquations (ZMod q) (Fin m ⊕ Fin l) (Fin n) :=
  ⟨unif _, regular _ n w, (ψ.iid (Fin m)).map fun e => Sum.elim e 0⟩

/-- **Proposition 11.1.** For each dimension `n` and each modulus `2 ^ J` ≤ n ^ (1/2 - ε) there is a law `χ n J` of errors that
are usually 0 and rarely more than 1, and for which LWE with a regular secret is hard. -/
def SmallErrorsAreHard (𝒜 : Attackers) : Prop :=
  ∀ ε > (0 : ℝ), ∃ χ : ℕ → ℕ → Law ℕ, ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ J : ℕ, 2 ^ J ≤ (n : ℝ) ^ (1 / 2 - ε) →
    (∀ i, (χ n J).pr (i ≤ ·) ≤ ((n : ℝ) ^ (-ε)) ^ i) ∧
    ∀ m w l : ℕ, m ≤ n ^ c → (n : ℝ) ^ ε ≤ w → 2 * w ≤ n → l ≤ (n : ℝ) ^ (1 - ε) →
      𝒜.DecisionHard (regularLWEWith (q := 2 ^ J) ((χ n J).map Nat.cast) n m w l) (n ^ c) (1 / (n ^ c : ℕ))

end DecodingToLWE
