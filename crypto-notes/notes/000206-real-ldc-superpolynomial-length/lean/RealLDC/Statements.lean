import RealLDC.Definitions

/-!
# What is proved

Logarithms are in base 2, as in the paper. A statement about `𝔽` covers both `ℝ` and `ℂ`, with the same constants.
-/

namespace RealLDC

open Filter Real

/-! ## The results (Section 1) -/

/-- **Theorem 1.2.** The length `n` of a linear `(q, ρ)`-locally decodable code with `k` message symbols. -/
def LengthBound : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ c > (0 : ℝ),
    ∀ (𝔽 : Type) [RCLike 𝔽] (k n : ℕ) (ρ : ℝ) (C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽),
      IsLocallyDecodable q ρ C → 4 * q ≤ ρ * k →
        c * logb 2 (ρ * k / q) ^ (q / (q - 1) : ℝ) / logb 2 (logb 2 (ρ * k / q)) ≤ logb 2 n

/-- **Equation (1.1).** For constant `q` and `ρ`, the length is `kᵗ` with `t = Ω((log k)^{1/(q-1)} / log log k)`. For
three queries this is `t = Ω(√(log k) / log log k)`. -/
def ExponentBound : Prop :=
  ∀ (q : ℕ) (ρ : ℝ), 2 ≤ q → 0 < ρ → ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ (𝔽 : Type) [RCLike 𝔽] (n : ℕ) (C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽), IsLocallyDecodable q ρ C →
      (k : ℝ) ^ (c * logb 2 k ^ (1 / (q - 1) : ℝ) / logb 2 (logb 2 k)) ≤ n

/-- **The title.** With constantly many queries and a constant fraction of errors, the length exceeds every fixed power
of `k`, for all large `k`. -/
def SuperpolynomialLength : Prop :=
  ∀ (q t : ℕ) (ρ : ℝ), 0 < ρ → ∀ᶠ k : ℕ in atTop,
    ∀ (𝔽 : Type) [RCLike 𝔽] (n : ℕ) (C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽), IsLocallyDecodable q ρ C → k ^ t < n

/-- **Corollary 1.3.** For a fixed modulus `m`, a matching vector family in `ℤ_m^d` has size at most
`exp(O((d log d)^{1 - 1/m}))`. -/
def MatchingVectorBound : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ c : ℝ, ∀ (d k : ℕ) (u u' : Fin k → Fin d → ZMod m), 2 ≤ d → IsMatchingVectorFamily u u' →
    k ≤ exp (c * (d * logb 2 d) ^ (1 - 1 / m : ℝ))

/-! ## Two consequences (Section 3) -/

/-- A linear locally correctable code with constantly many queries has dimension `n^{o(1)}`. -/
def CorrectableDimensionBound : Prop :=
  ∀ (q : ℕ) (ρ δ : ℝ), 0 < ρ → 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∀ (𝔽 : Type) [RCLike 𝔽] (C : Submodule 𝔽 (Fin n → 𝔽)), IsLocallyCorrectable q ρ C →
      Module.finrank 𝔽 C ≤ (n : ℝ) ^ δ

/-- For a fixed modulus and all large `s`, there is no matching vector family of size `2^s` in dimension `O(s log s)`. -/
def NoNearlyExponentialFamilies : Prop :=
  ∀ (m : ℕ) (c : ℝ), 2 ≤ m → 0 < c → ∀ᶠ s : ℕ in atTop,
    ∀ (d : ℕ) (u u' : Fin (2 ^ s) → Fin d → ZMod m), d ≤ c * s * logb 2 s → ¬IsMatchingVectorFamily u u'

/-! ## The theorems behind them (Section 4) -/

/-- **Theorem 4.1,** with the paper's constants. The hypergraph has `N` edges, at least `Δ` times as many as it has
vertices. The number `κ` is the expansion that the proof finds, and `2ℓ` is the length of its random walk. -/
def HypergraphBound : Prop :=
  ∀ (𝔽 : Type) [RCLike 𝔽] (V E : Type) [Fintype V] [Fintype E] (k q D : ℕ) (μ Δ : ℝ),
    TargetHypergraph 𝔽 V E k q D μ →
    let N : ℝ := Fintype.card E
    let κ : ℝ := 1 / (40 * q * 2 ^ q) * (logb 2 Δ / logb 2 N)
    let ℓ : ℕ := ⌈10 / κ * logb 2 (logb 2 N / κ)⌉₊
    let b : ℝ := 64 * q * 4 ^ q * D
    2 ≤ q → 1 ≤ D → 0 ≤ μ → 4 ≤ N → 1 < Δ → Δ ≤ N / Fintype.card V →
      1 / b ^ (2 * ℓ + 1) ^ (q - 1) ≤ μ + 1 / √Δ

/-- **Lemma 4.3.** The rows of the matrix of a `(q, ρ)`-locally decodable code have `(q, ρ/q)`-matchings. -/
def DecoderGivesMatchings : Prop :=
  ∀ (𝔽 : Type) [RCLike 𝔽] (k n q : ℕ) (ρ : ℝ) (C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽),
    IsLocallyDecodable q ρ C → HasMatchings q (ρ / q) C.toMatrix'.row

/-- **Proposition 4.4.** If `n` vectors have `(q, γ)`-matchings, then `(log γk)^{q/(q-1)} = O(log n log log n)`. -/
def MatchingsBound : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ c > (0 : ℝ),
    ∀ (𝔽 : Type) [RCLike 𝔽] (V : Type) [Fintype V] [Nonempty V] (k : ℕ) (γ : ℝ) (a : V → Fin k → 𝔽),
      HasMatchings q γ a → 4 ≤ γ * k →
        logb 2 (γ * k) ^ (q / (q - 1) : ℝ) ≤ c * (logb 2 (Fintype.card V) * logb 2 (logb 2 (Fintype.card V)))

/-- **The remark that ends Section 4.3.** If the inner products take at most `r` values, which lie in `Y`, then the exponent
`1 - 1/m` of Corollary 1.3 improves to `1 - 1/r`. -/
def FewValuesBound : Prop :=
  ∀ m r : ℕ, 2 ≤ m → 2 ≤ r → ∃ c : ℝ, ∀ (d k : ℕ) (u u' : Fin k → Fin d → ZMod m) (Y : Finset (ZMod m)), 2 ≤ d →
    IsMatchingVectorFamily u u' → Y.card ≤ r → (∀ i j, u i ⬝ᵥ u' j ∈ Y) →
      k ≤ exp (c * (d * logb 2 d) ^ (1 - 1 / r : ℝ))

/-! ## The definitions can be met -/

/-- The converse of Lemma 4.3, up to the factor `q`: a code whose rows have `(q, γ)`-matchings tolerates any fraction
`ρ < γ` of errors. -/
def MatchingsGiveDecoder : Prop :=
  ∀ (𝔽 : Type) [RCLike 𝔽] (k n q : ℕ) (ρ γ : ℝ) (C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽),
    0 < n → 0 ≤ ρ → ρ < γ → HasMatchings q γ C.toMatrix'.row → IsLocallyDecodable q ρ C

/-- **Section 2.1.** The Hadamard code has a position for each choice `v` of signs, which stores `± x₁ ± … ± x_k`. It is
decoded with two queries. -/
def HadamardCode : Prop :=
  ∀ (𝔽 : Type) [RCLike 𝔽] (k : ℕ), ∃ (e : (Fin k → ZMod 2) ≃ Fin (2 ^ k)) (C : (Fin k → 𝔽) →ₗ[𝔽] Fin (2 ^ k) → 𝔽),
    (∀ x v, C x (e v) = ∑ j, if v j = 0 then x j else -x j) ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 / 2 → IsLocallyDecodable 2 ρ C

/-- **Sections 1 and 4.3.** A matching vector family of size `k` in `ℤ_m^d` gives a complex code with `m` queries, `k` message
symbols and length `m^d`. The position `v` stores `∑ ω^(v ⬝ u' j) x j`, where `ω = exp(2πi/m)`. -/
def MatchingVectorCode : Prop :=
  ∀ (m d k : ℕ) (u u' : Fin k → Fin d → ZMod m), 2 ≤ m → IsMatchingVectorFamily u u' →
    ∃ (e : (Fin d → ZMod m) ≃ Fin (m ^ d)) (C : (Fin k → ℂ) →ₗ[ℂ] Fin (m ^ d) → ℂ),
      (∀ x v, C x (e v) = ∑ j, Complex.exp (2 * π * Complex.I * (v ⬝ᵥ u' j).val / m) * x j) ∧
        ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 / m → IsLocallyDecodable m ρ C

end RealLDC
