import MinRankToLPN.Conventions
import Shared.Complexity.Bits.Degree

/-!
# The parts of the garbled circuit, and what it gives (Section 12)

The wires are the monomials in a secret input `x`, so attaching a vector to each wire is the same as giving a polynomial in `x` with
vector values. Its value at the secret input is the paper's weighted sum.
-/

noncomputable section
namespace MinRankToLPN
open Complexity Cryptography PlainMinRank Module

/-- A vector has `D` positions, each with `m` elements of the field. Vectors are multiplied entry by entry. -/
abbrev Word (K : Type) (D m : ℕ) : Type := Fin D → Fin m → K

/-- The literal `(i, β)` is *active* at `x` if `x i = β`. -/
abbrev Literal (M : ℕ) : Type := Fin M × F2

/-- The least number of positions at which `e` lies outside a subspace of dimension at most `w`. -/
def outliers {K : Type} [Field K] {D m : ℕ} (w : ℕ) (e : Word K D m) : ℕ :=
  sInf {n | ∃ Λ : Submodule K (Fin m → K), finrank K Λ ≤ w ∧ Nat.card {ω // e ω ∉ Λ} = n}

variable (K : Type) [Field K] [Finite K] [Algebra F2 K] (D m : ℕ) (𝒟 : Tests) (ε : ℝ)

/-- **The gates of a layer (Proposition 11.5).** There is an array of pads `B j` that look uniform together with their `k` public vectors.
Their noise is a sum of `H` products, whose `u`-th factor depends only on `j u`. -/
def HasBlock (g H J k : ℕ) : Prop :=
  ∃ μ : Law ((Fin k → Word K D m) × ((Fin (g + 1) → Fin J) → Word K D m)), 𝒟.Near ε μ (unif _) ∧
    ∀ Θ B, (Θ, B) ∈ μ.support → ∃ α : Fin H → Fin (g + 1) → Fin J → Word K D m,
      (∀ h, ∀ u ≠ 0, ∀ j ω, IsBit (α h u j ω)) ∧ ∀ j, B j + ∑ h, ∏ u, α h u (j u) ∈ Submodule.span K (Set.range Θ)

/-- The pads of the inputs: a polynomial, and for each literal a list of `k` public polynomials with a secret. -/
structure InputPads (M k : ℕ) where
  sum : Str M → Word K D m
  vectors : Literal M → Fin k → Str M → Word K D m
  secret : Literal M → Str k

variable {K D m} in
/-- The polynomial that is left when the secrets of the literals that are active at `x` cancel their public vectors. -/
def InputPads.opened {M k : ℕ} (P : InputPads K D m M k) (x : Str M) : Str M → Word K D m :=
  P.sum + ∑ i, codeword (P.vectors (i, x i)) (P.secret (i, x i))

/-- **The inputs (Section 12.3, and Steps 2 and 3 of Section 12.4).** Opened at `x`, the polynomial has a sparse value at `x`, and
otherwise looks like a uniform polynomial of degree `d`. -/
def HasInputPads (d M k w : ℕ) (η : ℝ) : Prop :=
  ∃ μ : Law (InputPads K D m M k),
    (∀ P ∈ μ.support, DegLE P.sum d ∧ ∀ ℓ j, DegLE (P.vectors ℓ j) d ∧ ∀ x, x ℓ.1 ≠ ℓ.2 → P.vectors ℓ j x = 0) ∧
    (∀ x, (μ.ex fun P => outliers w (P.opened x x)) ≤ η * D) ∧
    ∀ x (p : Str M → Word K D m), DegLE p d → p x = 0 →
      𝒟.Near ε (μ.map fun P => (P.vectors, P.opened x + p)) (μ.map fun P => (P.vectors, P.opened x))

/-- **The labels (Section 12.2).** A commitment to a bit `τ`, with the opening `x`, gives two polynomials. The second computes `τ` from
`x`. The first is the error with which a circuit decrypts `k` bits for each literal. At `x` it is zero for the active literals, and for
the others it hides those bits. -/
def HasLabels (d M k : ℕ) : Prop :=
  ∃ commit : Str M → F2 → Law ((Str M → Literal M → Str k) × (Str M → F2)),
    (∀ x τ Δ t, (Δ, t) ∈ (commit x τ).support → DegLE Δ d ∧ DegLE t d ∧ t x = τ ∧ ∀ i, Δ x (i, x i) = 0) ∧
    (∀ x τ (c : Literal M → Str k), (∀ i, c (i, x i) = 0) →
      𝒟.Near ε ((commit x τ).map fun p => (fun y => p.1 y + c, p.2)) (commit x τ)) ∧
    𝒟.Near ε ((unif _).bind fun x => commit x 0) ((unif _).bind fun x => commit x 1)

variable {K D m} in
/-- Uniform public vectors, a uniform secret and independent noise. -/
def noisyCodeword (ι : Type) [Fintype ι] (ν : Law (Word K D m)) : Law ((ι → Word K D m) × Word K D m) :=
  ν.bind fun e => (unif (ι → K)).bind fun s => law fun Θ : ι → Word K D m => (Θ, ∑ j, s j • Θ j + e)

/-- **Random equations (our form of Proposition 12.1).** A noisy codeword with at most `k` *uniform* public vectors is pseudorandom, for
noise that lies in a subspace of dimension `w` at all but a fraction `η` of the positions, on average. -/
def HasRandomEquations (k w : ℕ) (η : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (ν : Law (Word K D m)), Fintype.card ι ≤ k ∧ (ν.ex fun e => outliers w e) ≤ η * D ∧
    𝒟.Near ε (noisyCodeword ι ν) (unif _)

end MinRankToLPN
