import LatticeGap.Definitions.Problems
import LatticeGap.Definitions.Scheme
/-!
# What is proved

Each definition whose comment begins in bold is proved in `LatticeGap.Main`, with no hypotheses left over.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Filter Matrix Real
open scoped RealInnerProductSpace

/-- The gap `3 n ^ (3/4)`. -/
def gap (n : ℕ) : ℝ := 3 * (n : ℝ) ^ (3 / 4 : ℝ)

/-- **The title.** If bounded-distance decoding with the gap `3 n ^ (3/4)` is hard in the worst case, for all large `n`,
then there is public-key encryption, namely the scheme with `ℓ = n` run at the precision `2 ^ (-n)`: its three
algorithms are polynomial-time Turing machines with fair coins, decryption fails with negligible probability, and it is
secure. As in the paper, solvers and attackers have no advice. `RandomPrimes` supplies a `PrimeChoice`. -/
def EncryptionFromDecoding : Prop := ¬ BDDIsEasy gap → ∀ P : PrimeChoice,
  ∃ E : ∀ n, Encryption (PublicKey n n) (SecretKey n n) F2 (Ciphertext n n),
    (∀ n, Implements (1 / 2 ^ n) (E n) (scheme P n n)) ∧
    Encryption.IsEfficient E ∧ (∃ δ, Negligible δ ∧ ∀ n, (E n).Correct (δ n)) ∧ IsSecure E

/-! ## Theorem 1.1 -/

/-- **The modulus can be chosen:** a uniformly random prime in the range can be drawn in polynomial time, to any
precision. -/
def RandomPrimes : Prop := ∃ P : PrimeChoice, ∀ n q q', (P.law n).mass q = (P.law n).mass q'

/-- **The scheme runs in polynomial time** in `n` and `ℓ`, to any precision (Section 7.3). -/
def SchemeIsEfficient : Prop := ∀ P : PrimeChoice,
  NearlySamplable (fun p : ℕ × ℕ => (scheme P p.1 p.2).gen) ∧
  NearlySamplable (fun x : Σ p : ℕ × ℕ, PublicKey p.1 p.2 × F2 => (scheme P x.1.1 x.1.2).enc x.2.1 x.2.2) ∧
  Efficient fun p : ℕ × ℕ => Function.uncurry (scheme P p.1 p.2).dec

/-- **Theorem 1.1, sizes.** A public key has `O(n³)` bits and a ciphertext has `O(ℓ n²)`. -/
def SchemeIsSmall : Prop := ∃ C : ℕ, ∀ (P : PrimeChoice) (n ℓ : ℕ) (μ : F2), 1 ≤ ℓ → ℓ ≤ n →
  ∀ v ∈ (view P n ℓ μ).support, codeLength v.1 ≤ C * n ^ 3 ∧ codeLength v.2 ≤ C * ℓ * n ^ 2

/-- **Theorem 1.1, correctness.** Decryption fails with probability at most `exp (-ℓ / 8)`. -/
def SchemeIsCorrect : Prop := ∀ᶠ n in atTop, ∀ (P : PrimeChoice) (ℓ : ℕ), (scheme P n ℓ).Correct (exp (-ℓ / 8))

/-- What the reduction is given. The first three numbers are written in unary, so polynomial time means polynomial in
`n`, `ℓ`, `1 / ε` and the length of the instance. -/
structure Input where
  n : ℕ
  ℓ : ℕ
  inverseAdvantage : ℕ
  target : Target
  radius : Binary ℚ

instance : Coded Input :=
  .comap (fun x => (x.n, x.ℓ, x.inverseAdvantage, x.target, x.radius))
    fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by cases h; rfl

/-- **Theorem 1.1, security.** One classical polynomial-time reduction, given as an oracle any distinguisher with
advantage `ε ≥ 2 ^ (-n / 100)` between the encryptions of 0 and of 1, solves every instance of `BDD(n, 3 n ^ (3/4))`
with probability at least `1 - 2 ^ (-n)`. -/
def DistinguisherDecodes : Prop := ∀ P : PrimeChoice,
  ∃ R : Reduction Input (fun x => View x.n x.ℓ) (fun x => Fin x.target.basis.dim → Binary ℤ), R.IsPolyTime ∧
    ∀ᶠ n : ℕ in atTop, ∀ ℓ ≤ n, ∀ ε : ℝ, 2 ^ (-n / 100 : ℝ) ≤ ε →
      ∀ D : View n ℓ → Law F2, ε ≤ advantage D (view P n ℓ 0) (view P n ℓ 1) →
        ∀ (t : Target) (d : ℚ), t.IsBDD d n (gap n) →
          1 - 1 / 2 ^ n ≤ (R.run ⟨n, ℓ, ⌈1 / ε⌉₊, t, ⟨d⟩⟩ D).pr t.IsClosest

/-! ## Corollary 11.5 -/

/-- **Corollary 11.5, first half.** With `ℓ = n` the scheme is secure, unless bounded-distance decoding is easy. -/
def SecureUnlessEasy : Prop := ∀ P : PrimeChoice, IsSecure (fun n => scheme P n n) ∨ BDDIsEasy gap

/-- **Corollary 11.5, second half.** If bounded-distance decoding is easy, so are these problems: decoding with no
radius given, the unique shortest vector problem, and `GapSVP` with a factor `O(n ^ (5/4) / √(log n))`. -/
def OtherProblems : Prop := ∃ C : ℝ, 0 < C ∧ (BDDIsEasy gap →
  DecodingIsEasy (fun n => 3.25 * (n : ℝ) ^ (3 / 4 : ℝ)) ∧
  UniqueSVPIsEasy (fun n => 3.25 * (n : ℝ) ^ (3 / 4 : ℝ)) ∧
  GapSVPIsEasy fun n => C * (n : ℝ) ^ (5 / 4 : ℝ) / √(logb 2 n))

/-! ## The smoothing theorem, and the uniform ratio -/

variable {n N q : ℕ}

/-- The lattice `L ⊗ qΛ_A*`: the pairs of `k`-tuples of vectors of `L` with `Y₂ ≡ Y₁ A` modulo `qL`. -/
def tensorDual (L : Submodule ℤ (Space N)) (A : Mat n q) : Set ((Fin (side n) → Space N) × (Fin (side n) → Space N)) :=
  {Y | (∀ i, Y.1 i ∈ L) ∧ ∀ j, ∃ u ∈ L, Y.2 j = ∑ i, ((A i j).val : ℝ) • Y.1 i + (q : ℝ) • u}

/-- **Theorem 10.1.** If `L` has rank `n` and `ρ(L) ≤ 1 + 2 ^ (-n)`, and `q ≥ 2 ^ n` is prime, then the mass `M A` of
`L ⊗ qΛ_A*` at the width `0.99 √q` has mean at most `1 + 2 ^ (-n / 50)` over a uniform matrix `A`. -/
def Smoothing : Prop := ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q], q.Prime → 2 ^ n ≤ q →
  ∀ (N : ℕ) (B : Fin n → Space N), LinearIndependent ℝ B → mass 1 (lattice B : Set (Space N)) ≤ 1 + 1 / 2 ^ n →
    ∃ M : Mat n q → ℝ, (unif (Mat n q)).ex M ≤ 1 + 2 ^ (-n / 50 : ℝ) ∧ ∀ A,
      HasSum (fun Y : tensorDual (lattice B) A =>
        ∏ i, rho (0.99 * √q) (Y.val.1 i) * rho (0.99 * √q) (Y.val.2 i)) (M A)

/-- `μ` is the law, modulo `q`, of the coordinates `⟨v, B i⟩` of a discrete Gaussian vector `v` of width `s` from the
dual lattice. The coordinates are integers, so the floor only changes their type. -/
def IsDualGaussian (B : Fin n → Space N) (s : ℝ) (μ : Law (Fin n → ZMod q)) : Prop :=
  ∀ c, μ.mass c =
    mass s {v ∈ dual (lattice B) | ∀ i, (⌊⟪v, B i⟫⌋ : ZMod q) = c i} / mass s (dual (lattice B) : Set (Space N))

open Classical in
/-- The ratio of two `k × n` matrices: a uniform solution `A` of `V₁ + A V₂ = 0`, if there is one. -/
def ratio [NeZero q] (V₁ V₂ : Matrix (Fin (side n)) (Fin n) (ZMod q)) : Law (Option (Mat n q)) :=
  if ∃ A : Mat n q, V₁ + A * V₂ = 0 then ((unif (Mat n q)).cond fun A => V₁ + A * V₂ = 0).map some else .pure none

/-- **A ratio is uniform long before its parts** (the abstract; Lemma 11.1 without the noise). Suppose that the width 1
smooths `L*`. At the width `√q / 0.99` a Gaussian vector of `L*` can be far from uniform modulo `q`, but from that width
on the ratio of two matrices of such vectors is uniform. -/
def RatioIsUniform : Prop := ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q], q.Prime → 2 ^ n ≤ q →
  ∀ (N : ℕ) (B : Fin n → Space N), LinearIndependent ℝ B → mass 1 (lattice B : Set (Space N)) ≤ 1 + 1 / 2 ^ n →
    ∀ s ≥ √q / 0.99, ∃ μ : Law (Fin n → ZMod q), IsDualGaussian B s μ ∧
      Close (2 ^ (-n / 55 : ℝ))
        ((μ.iid (Fin (side n))).bind fun V₁ => (μ.iid (Fin (side n))).bind fun V₂ => ratio (.of V₁) (.of V₂))
        ((unif (Mat n q)).map some)

end LatticeGap
