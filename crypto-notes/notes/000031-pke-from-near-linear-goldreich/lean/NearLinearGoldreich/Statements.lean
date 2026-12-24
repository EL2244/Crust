import NearLinearGoldreich.Definitions

/-! # Public-key encryption from Goldreich's function without polynomial stretch

The scheme runs in polynomial time without advice. -/

namespace NearLinearGoldreich
open Filter Complexity Cryptography
open Real (logb)

/-- **Theorem 1.1.** There is a constant ξ > 0 such that n^(1 + ε) outputs suffice for public keys, where ε = 1/(log n)^ξ. -/
def Headline : Prop := ∃ ξ > (0 : ℝ), StretchSuffices fun n => 1 / logb 2 n ^ ξ

/-- **Theorem 6.3.** The predicate, the length of the parities and the noise rate may also vary with n. There is a polynomial-time
scheme for one bit, of size t at the security parameter t, that is secure under either assumption. That is, let S = 2^((log t)^A) and
δ = 1/S, for any A and large t. Then all keys but a fraction δ always decrypt correctly, and circuits of size S have advantage at
most δ in an adaptive chosen-ciphertext attack. -/
def MainTheorem : Prop := ∃ ξ > (0 : ℝ), ∃ (p s c : ℕ → ℕ) (E : ∀ t, Encryption (Str (p t)) (Str (s t)) F2 (Str (c t))),
  Encryption.IsEfficient E ∧ (∀ᶠ t in atTop, (E t).HasSize t) ∧
    (LocalFunctionAssumption ξ ∨ SparseLpnAssumption ξ →
      QuasiPolynomially fun t S δ => (E t).CorrectForMostKeys δ ∧ (E t).CCA S δ)

/-- **The stretch is less than polynomial.** Whatever ξ is, Theorem 1.1 allows a number of outputs whose exponent tends to 1. -/
def LessThanPolynomialStretch : Prop := ∀ ξ > (0 : ℝ), ∃ m, HasStretch (fun n => 1 / logb 2 n ^ ξ) m ∧
  ∀ σ > (1 : ℝ), ∀ᶠ n : ℕ in atTop, m n ≤ (n : ℝ) ^ σ

/-- **A consequence with no unnamed constant,** which the paper does not state: ε = 1/(log log n)^j suffices, for any j. This is of
interest for j ≥ 1, and j ≥ 2 is out of reach for composing the generator with itself (Section 2.2). -/
def ExplicitCase : Prop := ∀ j : ℕ, StretchSuffices fun n => 1 / logb 2 (logb 2 n) ^ j

end NearLinearGoldreich
