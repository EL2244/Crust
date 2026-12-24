import AlekhnovichSize.Definitions

/-!
# Why encryption from random codes is so large: the results

An asymptotic bound is stated as "for all large `λ`, every scheme with `λ` bits of security satisfies ...". So the bound holds
from some point on that depends only on the constants, and it applies to every family of schemes.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Filter Matrix Real

/-! ## No efficient decryption beats the count -/

/-- **Theorem 3.1.** Suppose that low-noise LPN is hard. Let an Alekhnovich-type KEM have polynomial size, and let both the KEM
and its decoding problem `SD(2k, k, t)` have `λ` bits of security. If it fails at most half of the time, it sends at least
`6.32 λ^(5/2)` bits, and if it almost never fails, at least `12.44 λ^(5/2)`. The paper's `o(1)` fits in the rounding of the two
constants. -/
def SizeBound : Prop :=
  LowNoiseLPN → ∀ c : ℕ, ∀ᶠ lam : ℕ in atTop, ∀ (k ℓA ℓB t : ℕ) (K : AlekhnovichKEM (.square k ℓA ℓB t)), K.Achieves lam c →
    (K.failure ≤ 1 / 2 → 6.32 * (lam : ℝ) ^ (5 / 2 : ℝ) ≤ K.pkLength + K.ctLength) ∧
    (K.failure ≤ 1 / 2 ^ lam → 12.44 * (lam : ℝ) ^ (5 / 2 : ℝ) ≤ K.pkLength + K.ctLength)

/-- **Theorem A.2(a).** If the recipient has at most `λ / lg² λ` vectors, then `|pk| ⋅ |ct| ≥ (c(φ)² / 4 - o(1)) λ⁵`. This needs no
assumption on LPN. -/
def ProductBound : Prop :=
  ∀ (φ ε : ℝ) (c : ℕ), 0 ≤ φ → 0 < ε → ∀ᶠ lam : ℕ in atTop, ∀ (P : Exchange) (K : AlekhnovichKEM P),
    K.Achieves lam c → K.failure ≤ min (1 / 2) (2 ^ (-φ * lam)) → P.ℓA ≤ lam / logb 2 lam ^ 2 →
      (sizeConstant φ ^ 2 / 4 - ε) * (lam : ℝ) ^ 5 ≤ K.pkLength * K.ctLength

/-- **Theorem A.2(b).** If the recipient has that few vectors, or low-noise LPN is hard, then
`|pk| + |ct| ≥ (c(φ) - o(1)) λ^(5/2)`. -/
def SumBound : Prop :=
  ∀ (φ ε : ℝ) (c : ℕ), 0 ≤ φ → 0 < ε → ∀ᶠ lam : ℕ in atTop, ∀ (P : Exchange) (K : AlekhnovichKEM P),
    K.Achieves lam c → K.failure ≤ min (1 / 2) (2 ^ (-φ * lam)) → P.ℓA ≤ lam / logb 2 lam ^ 2 ∨ LowNoiseLPN →
      (sizeConstant φ - ε) * (lam : ℝ) ^ (5 / 2 : ℝ) ≤ K.pkLength + K.ctLength

/-- The bound matches the count: `c(0)` is the best constant that the count gives for any overlap `θ`. -/
def MatchesCount : Prop := IsGLB (count '' Set.Ioi 0) (sizeConstant 0)

/-- `c(0) = 6.32…`, `c(1/2) = 10.64…` and `c(1) = 12.44…`. -/
def Constants : Prop :=
  sizeConstant 0 ∈ Set.Ioo 6.32 6.33 ∧ sizeConstant (1 / 2) ∈ Set.Ioo 10.64 10.65 ∧ sizeConstant 1 ∈ Set.Ioo 12.44 12.45

/-- **Remark A.12.** If Prange's exponent is optimal, then the KEM of Section 2, with an efficient error-correcting code,
meets the hypotheses of the bound, fails with probability `o(1)`, and sends `(c(0) + o(1)) λ^(5/2)` bits. -/
def Tightness : Prop :=
  PrangeOptimal → ∃ c : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ lam : ℕ in atTop, ∃ (k ℓ t : ℕ) (encode : Str lam → _) (decode : _),
    let K := usualKEM (.square k ℓ ℓ t) encode decode
    HasCirc encode (lam ^ c) ∧ K.Achieves lam c ∧ K.failure ≤ ε ∧
      K.pkLength + K.ctLength ≤ (sizeConstant 0 + ε) * (lam : ℝ) ^ (5 / 2 : ℝ)

/-! ## Cleverer keys do not avoid the square -/

/-- **Theorem 4.2.** An efficient one-bit scheme with `λ` bits of security has length `n = Ω(λ² / lg λ)`, however the `O(lg λ)`
words of its public key are made. -/
def LengthBound : Prop :=
  ∀ c : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ lam : ℕ in atTop, ∀ (k : ℕ) (E : OneBitScheme k),
    E.IsEfficient lam c → BitSecure lam E.Hides → κ * lam ^ 2 / logb 2 lam ≤ 2 * k

/-- `SD(n, n/2, ⌈c₀ √(n lg n)⌉)` is infinitely-often hard. -/
def DecodingHard (c₀ : ℝ) : Prop := InfinitelyOften fun k => Unpredictable (SD (2 * k) k (criticalWeight c₀ (2 * k)))

/-- **Theorem 4.3.** Some efficient one-bit scheme with a key of `O(lg n)` words is infinitely-often secure if and only if
decoding is infinitely-often hard. -/
def DecodingNecessary : Prop := (∃ E, SecureFamily E) ↔ ∃ c₀ > 0, DecodingHard c₀

/-- If decoding is hard, then the usual scheme is secure. So it is secure as soon as any scheme is. -/
def UsualKeySuffices : Prop := ∀ c₀ > 0, DecodingHard c₀ → SecureFamily fun k => usualScheme k (criticalWeight c₀ (2 * k))

/-- **The key of a secure scheme hides a sparse vector** (the first claim of Lemma B.4(ii)). Let the scheme have size `W`,
correlation `α` and `λ ≥ C (lg W + a)` bits of security, where `a = ln (2^ℓ h / α) + 1`. Then some sum `v Y` of the key's words that
carries the message is, with probability at least `e^(-a)`, a sum `z B` of rows of `B` plus at most `a n / λ` errors. These leave
the usual rule of decryption a bias of at least `e^(-a)`, which is the paper's condition `ρ |ξ| ≤ a`. -/
def KeyHidesSparseVector : Prop :=
  ∃ C : ℕ, ∀ (k W : ℕ) (E : OneBitScheme k) (α lam : ℝ), E.HasSize W → 0 < α → α ≤ E.correlation → BitSecure lam E.Hides →
    let a := log (2 ^ E.ℓ * E.h / α) + 1
    C * (logb 2 W + a) ≤ lam → ∃ v, v ⬝ᵥ E.c = 1 ∧
      exp (-a) ≤ E.recipient.ex fun (keygen, _) => (unif (Words k k)).pr fun B => ∃ z ξ,
        v ᵥ* keygen B = z ᵥ* B + ξ ∧ lam * hammingNorm ξ ≤ a * (2 * k) ∧ exp (-a) ≤ (1 - 2 * E.p) ^ hammingNorm ξ

/-- **Theorem B.3,** the quantitative statement behind Theorems 4.2 and 4.3. Under the same hypotheses, decoding
`t = ⌈2 √(a n)⌉` errors at length `n - O(t)` has `λ - O(a + lg n)` bits of security. -/
def AnyKey : Prop :=
  ∃ C C₁ C₂ : ℕ, ∀ (k W : ℕ) (E : OneBitScheme k) (α lam : ℝ), E.HasSize W → 0 < α → α ≤ E.correlation →
    BitSecure lam E.Hides →
    let a := log (2 ^ E.ℓ * E.h / α) + 1
    let t := ⌈2 * √(a * (2 * k))⌉₊
    C * (logb 2 W + a) ≤ lam →
      ∃ k', k' + C₁ * t = k ∧ t ≤ k' ∧ BitSecure (lam - C₂ * (a + logb 2 (2 * k))) (Unpredictable (SD (2 * k') k' t))

/-! ## Linear tests force the square for every code -/

/-- **Theorem C.1.** Take any code `C` with `r ≥ 1` parity checks, and any distributions `P` and `Q` for the two parties' errors.
If the recipient's noise has bias at least `2^(-σ)`, and all linear tests on the public key and on the ciphertext have bias at most
`2^(-τ)`, then `τ (2τ - 6σ - 1) ≤ σ r`. The first and last hypotheses concern root mean squares, the last over a uniform public
key. -/
def LinearTests : Prop :=
  ∀ (n r : ℕ) (C : Submodule F2 (Str n)) (P Q : Law (Str n)) (σ τ : ℝ), Module.finrank F2 C + r = n → 0 < r → 0 ≤ σ → 0 < τ →
    2 ^ (-2 * σ) ≤ (P.ex fun e => Q.bias e ^ 2) →
    (∀ a ∈ C.perp, a ≠ 0 → |P.bias a| ≤ 2 ^ (-τ)) →
    ((unif (Str n)).ex fun u => ⨆ x : C, Q.bias (u + x) ^ 2) ≤ 2 ^ (-2 * τ) →
      τ * (2 * τ - 6 * σ - 1) ≤ σ * r

end AlekhnovichSize
