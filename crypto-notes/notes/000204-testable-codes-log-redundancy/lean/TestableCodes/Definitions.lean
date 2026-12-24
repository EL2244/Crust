import Shared.Algebra.Codes.Defs
import Shared.Probability.Fourier.Definitions
import Shared.Probability.Gaussian.Definitions

/-!
# Definitions

Everything that `Statements.lean` mentions, apart from textbook notions. Of those, a `LinearCode F₂ ι` is a subspace of
the words `ι → F₂`, and a `Law α` is a probability distribution with finite support. It has probabilities `pr` and
expectations `ex`. The uniform law is `unif`, `law X` is the distribution of a function `X` of uniform coins, and `iid`
draws independent samples. We write `#S` for the size of a set, `⬝ᵥ` for the dot product, and `*ᵥ` for the product of a
matrix and a vector.
-/

noncomputable section

namespace TestableCodes
open Finset Matrix

/-- The field with two elements. -/
abbrev F₂ := ZMod 2

/-! ## Codes and tests

The parity checks of a code are the words of its dual code. The word `x` violates the check `c` if `c ⬝ᵥ x = 1`. -/

section
variable {ι : Type} [Fintype ι]

/-- The **redundancy** of a code is the number of its independent parity checks. -/
def redundancy (𝒞 : LinearCode F₂ ι) : ℕ := 𝒞.dual.dim

/-- The Hamming distance from a word to the nearest codeword. It is finite, since zero is a codeword. -/
def distanceTo (𝒞 : LinearCode F₂ ι) (x : ι → F₂) : ℕ := (Code.distTo 𝒞 x).toNat

/-- A **spot check** reads some positions, chosen in advance, and gives a verdict on the bits that it finds there.
A nonadaptive test is a random spot check. -/
structure SpotCheck (ι : Type) where
  queries : Finset ι
  verdict : (queries → F₂) → Prop

def SpotCheck.Accepts (t : SpotCheck ι) (x : ι → F₂) : Prop := t.verdict fun z => x z

/-- A **local test** for a code of length `N` and distance `d` makes at most `N / d` queries, accepts every codeword,
and rejects every word at distance `d / 3` or more from the code with probability at least `1 / 4`. These are the
constants of Theorem 1.1. -/
structure IsLocalTest (𝒞 : LinearCode F₂ ι) (d : ℕ) (T : Law (SpotCheck ι)) : Prop where
  few_queries : ∀ t ∈ T.support, (#t.queries : ℝ) ≤ Fintype.card ι / d
  accepts : ∀ x ∈ 𝒞, T.pr (·.Accepts x) = 1
  rejects : ∀ x, (d / 3 : ℝ) ≤ distanceTo 𝒞 x → 1 / 4 ≤ T.pr (¬·.Accepts x)

/-- The spot check that evaluates the parity checks `c j`, and rejects if one of them is violated. -/
def SpotCheck.ofChecks {m : ℕ} (c : Fin m → ι → F₂) : SpotCheck ι where
  queries := {z | ∃ j, c j z ≠ 0}
  verdict bits := ∀ j, ∑ z, bits z * c j z = 0

end

/-! ## Buckets -/

/-- The positions of our codes are the strings of `n` bits, so the length is `N = 2 ^ n`. -/
abbrev Position (n : ℕ) := Fin n → F₂

abbrev Word (n : ℕ) := Position n → F₂

/-- A **hash** `φ` is a linear map that puts the position `z` into the bucket `φ *ᵥ z`, one of `2 ^ K` buckets. -/
abbrev Hash (K n : ℕ) := Matrix (Fin K) (Fin n) F₂

/-- A number `n` with a nonempty list of hashes on `Position n`. This is what our construction prints. -/
abbrev HashList (K : ℕ) := Σ n M : ℕ, Fin (M + 1) → Hash K n

section
variable {K n : ℕ}

/-- The code is closed under shifts of the positions. Here `translate t x` is the word `z ↦ x (z - t)`. -/
def TranslationInvariant (V : LinearCode F₂ (Position n)) : Prop := ∀ t, ∀ x ∈ V, translate t x ∈ V

/-- The indicator of the bucket `y`. -/
def bucket (φ : Hash K n) (y : Fin K → F₂) : Word n := fun z => if φ *ᵥ z = y then 1 else 0

/-- The number of buckets in which a word has odd parity. The paper writes `|φ⁎ w|`. -/
def oddBuckets (φ : Hash K n) (x : Word n) : ℕ := #{y | bucket φ y ⬝ᵥ x ≠ 0}

/-- The words that have even parity in every bucket of every hash in a list. -/
def bucketCode {J : Type} (hashes : J → Hash K n) : LinearCode F₂ (Position n) :=
  .ofParityCheck (.of fun p : J × (Fin K → F₂) => bucket (hashes p.1) p.2)

/-- A uniform bucket of a random hash. -/
def randomBucket (Φ : Law (Hash K n)) : Law (Word n) := Φ.bind fun φ => law (bucket φ)

/-- The test that reads `m` independent random buckets, and rejects if one of them has odd parity. -/
def bucketTest (Φ : Law (Hash K n)) (m : ℕ) : Law (SpotCheck (Position n)) :=
  ((randomBucket Φ).iid (Fin m)).map .ofChecks

/-- The random hash `Φ` **counts errors**, up to `d` of them and with relative loss `γ`, for the code whose space of
parity checks is `V`. These are the properties in Theorem 7.1. -/
structure CountsErrors (V : LinearCode F₂ (Position n)) (Φ : Law (Hash K n)) (d : ℕ) (γ : ℝ) : Prop where
  invariant : TranslationInvariant V
  surjective : ∀ φ ∈ Φ.support, Function.Surjective (φ *ᵥ ·)
  /-- (a) Every bucket is a parity check. -/
  bucket_mem : ∀ φ ∈ Φ.support, ∀ y, bucket φ y ∈ V
  /-- (b) A few positions usually land in different buckets. -/
  separates : ∀ S : Finset (Position n), #S ≤ 100 * d → 1 - γ ≤ Φ.pr fun φ => Set.InjOn (φ *ᵥ ·) S
  /-- (c) Errors cannot hide by cancelling, however many there are. -/
  many_odd : ∀ x, (1 - γ) * (min (distanceTo V.dual x) d : ℕ) ≤ Φ.ex fun φ => oddBuckets φ x

end

/-! ## Cayley graphs -/

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The random walk on the **weighted Cayley graph** of `V` with the weights `𝒟`. A step adds a sample from `𝒟`. -/
def cayleyWalk [Add V] (𝒟 : Law V) : Matrix V V ℝ := .of fun v v' => 𝒟.pr fun c => v + c = v'

/-- The **expansion** of `S` is the probability that one step of the walk `P` from a uniform vertex of `S` leaves
`S`. -/
def expansion (P : Matrix V V ℝ) (S : Finset V) : ℝ := (∑ v ∈ S, ∑ v' ∈ Sᶜ, P v v') / #S

end

/-! ## Influences and noise stability -/

/-- The **degree-`d` influence** of the position `z` on a real function of the words in `V`. It is the Fourier weight on
the sets of at most `d` positions that contain `z`. Here `Cube.chi S f` is `±1` according to the parity of `f` on
`S`. -/
def lowInfluence {ι : Type} [Fintype ι] [DecidableEq ι] {V : LinearCode F₂ ι} (d : ℕ) (A : V → ℝ) (z : ι) : ℝ :=
  ∑ S : Finset ι with z ∈ S ∧ #S ≤ d, ((unif V).ex fun f => A f * Cube.chi S f.1) ^ 2

/-- The **Gaussian noise stability** `Γ_ρ (p)` is the probability that two standard Gaussians with correlation `ρ` are
both below their `p`-quantile. They are `x` and `ρ x + √(1 - ρ²) y`, for independent standard Gaussians `x` and `y`. -/
def gaussianStability (ρ p : ℝ) : ℝ :=
  (stdNormal.prod stdNormal).real {g | normalCDF g.1 ≤ p ∧ normalCDF (ρ * g.1 + √(1 - ρ ^ 2) * g.2) ≤ p}

end TestableCodes
