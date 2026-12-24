import ThresholdCircuits.Definitions
import Shared.Algebra.MvPolynomial.Multiplicity
import Shared.LinearAlgebra.Definitions.Spectral

/-!
# The statements

First come the three lower bounds of the introduction, and then the theorems from which they are derived.
All of them are proved in `Main.lean`, with no hypotheses.

Besides Mathlib and `Definitions.lean`, they use a few standard notions of the shared library. `Law` is a probability
distribution with finite support, and `Matrix.opNorm` is a name for Mathlib's operator norm. `VanishesToOrder`, which
only `Certificate` mentions, is defined at the top of `Shared/Algebra/MvPolynomial/Multiplicity.lean`.
-/

noncomputable section

namespace ThresholdCircuits

open Real Filter

/-! ## Threshold circuits -/

/-- **Inner product is hard for depth-two threshold circuits.** A circuit that is right on 51% of the inputs, or that
has any other constant advantage, has `2 ^ Ω(n ^ (1/12))` gates. -/
def InnerProductIsHard : Prop :=
  ∀ α > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ C : DepthTwoCircuit (Fin n ⊕ Fin n),
    1 / 2 + α ≤ fraction (fun x y => C.eval (Sum.elim x y) = innerProduct x y) →
    (2 : ℝ) ^ (c * (n : ℝ) ^ (1 / 12 : ℝ)) ≤ C.size

/-- The trade-off between the size of a circuit and its advantage `α`. -/
def CircuitTradeoff : Prop :=
  ∃ c > (0 : ℝ), ∀ n ≥ 1, ∀ α > (0 : ℝ), ∀ C : DepthTwoCircuit (Fin n ⊕ Fin n),
    1 / 2 + α ≤ fraction (fun x y => C.eval (Sum.elim x y) = innerProduct x y) →
    c * (n : ℝ) ^ (1 / 4 : ℝ) ≤
      α⁻¹ ^ 6 * logb 2 (2 / α) * logb 2 (2 * C.size * n) ^ 2 * logb 2 (2 * C.size * n / α)

/-! ## Rigidity -/

/-- **The Walsh–Hadamard matrix is rigid.** Outside characteristic 2, a matrix that agrees with it on a `1/2 + α`
fraction of the entries has rank `2 ^ Ω(α² √n)`. -/
def Rigidity : Prop :=
  ∃ c > (0 : ℝ), ∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ n ≥ 1, ∀ α > (0 : ℝ), ∀ L : Matrix (Bits n) (Bits n) F,
    1 / 2 + α ≤ fraction (fun x y => L x y = walshHadamard F n x y) →
    (2 : ℝ) ^ (c * α ^ 2 * √n) ≤ 1 + L.rank

/-- Rigidity with explicit constants, for a tiny fraction of the entries. -/
def ExplicitRigidity : Prop :=
  ∀ (F : Type) [Field F], ∀ n ≥ 4000, Even n → ∀ L : Matrix (Bits n) (Bits n) F,
    CharZero F ∧ L.rank ≤ (2 : ℝ) ^ (√n / 3) ∨ (2 : F) ≠ 0 ∧ L.rank ≤ (2 : ℝ) ^ (√n / 45) - 1 →
    1 / 2 ^ 256 / 3 < fraction fun x y => L x y ≠ walshHadamard F n x y

/-! ## Communication -/

/-- After any preprocessing, inner product still needs circuits of size `2 ^ Ω(n ^ (1 / (2h + 2)))` in depth `h`. -/
def PreprocessingDoesNotHelp : Prop :=
  ∀ h ≥ 1, ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ s, HasCircuitAfterPreprocessing (@innerProduct n) s h →
    (2 : ℝ) ^ (c * (n : ℝ) ^ (1 / (2 * h + 2) : ℝ)) ≤ s

/-- The problems that have such circuits of size `2 ^ polylog(n)` and constant depth are exactly those of `PHcc`. -/
def HierarchyIsConstantDepth : Prop :=
  ∀ f : Problem, f ∈ PHcc ↔
    ∃ (s : ℕ → ℕ) (h : ℕ), Shared.QuasiPolyBounded s ∧ ∀ n, HasCircuitAfterPreprocessing (f n) (s n) h

/-- **Inner product is outside the polynomial hierarchy of communication complexity.** It separates the hierarchy from
⊕P and from polynomial space. -/
def CommunicationClassesDiffer : Prop :=
  @innerProduct ∉ PHcc ∧ @innerProduct ∈ ParityPcc ∧ ParityPcc ⊆ PSPACEcc ∧ ¬ParityPcc ⊆ PHcc ∧ PHcc ⊂ PSPACEcc

/-! ## A crossing cannot be shortened -/

/-- **A crossing cannot be appreciably shortened.** Let `L₁` be the length of a tree through its four ends. If the
crossing is a linear combination of `D` networks with real entries that all save some length, then the saving is at most
about `L₁ log D`, however many bits the two wires carry. -/
def CrossingCannotBeShortened : Prop :=
  ∀ (X : Crossing) (L₁ saving : ℝ) (D : ℕ) (G : Fin D → X.Network) (coefficient : Fin D → ℝ),
    X.EndsConnectedBy L₁ → (∀ i, (G i).length ≤ X.length - saving) →
    ∑ i, coefficient i • (G i).value = 1 →
    saving < L₁ * Nat.clog 2 D + 2 * L₁ + 2

/-- **The theorem on crossings,** for approximate sums. Suppose that the crossing has a binary expansion whose digits
`Z j` are integer matrices, and that each digit is close to a real linear combination `Y j` of short networks with
integer entries. The combinations have total norm at most `Γ`, and the errors at most `δ`. Then the saving is at most
about `L₁ log D + L₁ / θ`, where `θ` says how small `δ` is against `Γ`. -/
def CrossingTheorem : Prop :=
  ∀ (X : Crossing) (L₁ saving : ℝ) (D j₀ : ℕ) (G : Fin D → X.Network)
    (Z : Fin j₀ → X.Operator ℤ) (Y : Fin j₀ → X.Operator ℝ) (Γ δ θ : ℝ),
    X.EndsConnectedBy L₁ → (∀ i, (G i).IsIntegral ∧ (G i).length ≤ X.length - saving) →
    ∑ j : Fin j₀, (2 : ℤ) ^ (j : ℕ) • Z j = 1 →
    (∀ j, Y j ∈ Submodule.span ℝ (Set.range fun i => (G i).value)) →
    ∑ j, (Y j).opNorm ≤ Γ → ∑ j, ((Z j).map (Int.cast : ℤ → ℝ) - Y j).opNorm ≤ δ →
    1 ≤ Γ → 0 < δ → δ < 1 → 0 < θ → θ < 1 → 4 * Γ ^ θ * δ ^ (1 - θ) ≤ 1 →
    θ * (saving - L₁ * Nat.clog 2 D) < L₁ + 1

/-! ## Three steps on the way -/

/-- **The crossing identity.** Two wires `a = c` and `b = d` are a sum of polynomially many integer tensors, each with
rank at most `2 ^ r` across `ab | cd` and at most `2 ^ r'` across `ad | bc`, where `r² + r'²` is about
`2 (n₁² + n₂²)`. The ranks are taken over `ℤ`, which is the same as over `ℚ`. -/
def CrossingIdentity : Prop :=
  ∃ C : ℕ, ∀ N n₁ n₂ : ℕ, 1 ≤ N → n₁ ≤ N → n₂ ≤ N →
    ∃ m ≤ C * N ^ 2, ∃ T : Fin m → Bits n₁ → Bits n₂ → Bits n₁ → Bits n₂ → ℤ,
      (∀ a b c d, ∑ j, T j a b c d = if a = c ∧ b = d then 1 else 0) ∧
      ∀ j, ∃ r r' : ℕ,
        (Matrix.of fun ab cd : Bits n₁ × Bits n₂ => T j ab.1 ab.2 cd.1 cd.2).rank ≤ 2 ^ r ∧
        (Matrix.of fun ad cb : Bits n₁ × Bits n₂ => T j ad.1 cb.2 cb.1 ad.2).rank ≤ 2 ^ r' ∧
        √(r ^ 2 + r' ^ 2) ≤ √(2 * (n₁ ^ 2 + n₂ ^ 2)) + C * logb 2 (2 * N)

open MvPolynomial in
/-- **A polynomial that certifies rigidity.** It has coefficients in `ℤ[1/2]`, is a nonzero integer at the
Walsh–Hadamard matrix, is bounded, and vanishes to high order at every sum of a low-rank matrix and a sparse matrix. -/
def Certificate : Prop :=
  ∀ n ≥ 4000, Even n → ∀ᶠ N : ℕ in atTop, ∃ G : MvPolynomial (Bits n × Bits n) ℂ,
    G.IsHomogeneous (3 * N) ∧ (∀ m, ∃ (z : ℤ) (e : ℕ), G.coeff m = z / 2 ^ e) ∧
    (∃ z : ℤ, z ≠ 0 ∧ eval (fun p => walshHadamard ℂ n p.1 p.2) G = z) ∧
    (∀ M, (∀ p, ‖M p‖ ≤ 1) → ‖eval M G‖ ≤ 64 ^ N) ∧
    ∀ L E : Matrix (Bits n) (Bits n) ℂ, L.rank ≤ (2 : ℝ) ^ (√n / 3) → fraction (E · · ≠ 0) ≤ 1 / 2 ^ 256 / 3 →
      G.VanishesToOrder (fun p => (L + E) p.1 p.2) ⌈(N / 2 : ℝ)⌉₊

/-- **Probabilistic sign rank.** A random matrix of rank at most `R`, whose entries range over `B` binary orders of
magnitude, cannot tell the entries `1` of the Walsh–Hadamard matrix from the entries `-1` by its signs with an advantage
`γ`, unless `R` or `B` is large or `γ` is small. -/
def ProbabilisticSignRank : Prop :=
  ∃ c > (0 : ℝ), ∀ n ≥ 2, Even n → ∀ (R : ℕ) (B γ p : ℝ), 1 ≤ R → 2 ≤ B → 0 < γ →
    ∀ μ : Law (Matrix (Bits n) (Bits n) ℝ),
      (∀ P ∈ μ.support, P.rank ≤ R ∧ ∀ x y, 1 ≤ |P x y| ∧ |P x y| ≤ 2 ^ B) →
      (∀ x y, walshHadamard ℝ n x y = 1 → p + γ ≤ μ.pr fun P => 0 < P x y) →
      (∀ x y, walshHadamard ℝ n x y = -1 → (μ.pr fun P => 0 < P x y) ≤ p) →
      c * (n : ℝ) ^ (1 / 4 : ℝ) ≤ γ⁻¹ ^ 6 * logb 2 (2 / γ) * logb 2 B ^ 2 * logb 2 (2 * R / γ)

end ThresholdCircuits
