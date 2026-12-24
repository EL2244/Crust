import Shared.Algebra.Codes.Defs
import Shared.Probability.Definitions
import Shared.Cryptography.Definitions.NoisyEquations

/-!
# Balanced codes, their minors, and decoding with hints

As in the paper, a code is given by a tall matrix with one row for each position.
-/

noncomputable section

namespace RandomShortening

open Complexity Cryptography Finset Matrix

/-! ## Codes and minors -/

section Codes

variable {F ι : Type} [Field F] {k₀ b n : ℕ}

/-- The code of a matrix is its column space. The codeword of the message `x` has the symbol `A i ⬝ᵥ x` at position `i`. -/
def code (A : Matrix ι (Fin k₀) F) : LinearCode F ι := LinearMap.range A.mulVecLin

/-- Shorten `C` at the positions in `pool`, and restrict the result to the positions in `J`. -/
def minor (C : LinearCode F ι) (J : Fin n → ι) (pool : Fin b → ι) : LinearCode F (Fin n) :=
  (C.vanishingOn (Set.range pool)).restrict J

/-- The minor in terms of rows: the values, at the kept vectors `J`, of the messages orthogonal to all of the pool. -/
def minorOfRows (J : Fin n → Fin k₀ → F) (pool : Fin b → Fin k₀ → F) : LinearCode F (Fin n) :=
  (LinearMap.ker (Matrix.of pool).mulVecLin).map (Matrix.of J).mulVecLin

/-- A random code: the column space of a uniform `n × k` matrix. -/
def randomCode (F : Type) [Field F] [Finite F] (n k : ℕ) : Law (LinearCode F (Fin n)) :=
  (unif (Matrix (Fin n) (Fin k) F)).map code

variable [Fintype ι]

/-- The minor on `J` after shortening at `b` positions, drawn independently and uniformly among those not forbidden. -/
def randomMinor [Nonempty ι] (C : LinearCode F ι) (J : Fin n → ι) (forbidden : Finset ι) (b : ℕ) :
    Law (LinearCode F (Fin n)) :=
  (((unif ι).cond (· ∉ forbidden)).iid (Fin b)).map (minor C J)

/-- Lower the dimension of `C` by `b`, by shortening at one random position after another. A position is drawn again if it is
forbidden, or if shortening there would change nothing. -/
def shortenBy [Nonempty ι] (C : LinearCode F ι) (forbidden : Finset ι) : (b : ℕ) → Law (LinearCode F ι)
  | 0 => pure C
  | b + 1 => do
    let C' ← shortenBy C forbidden b
    let i ← ((unif ι).cond (· ∉ forbidden)).cond fun i => ∃ c ∈ C', c i ≠ 0
    return C'.vanishingOn {i}

/-- In the codeword of every nonzero message, the fractions of zeros and of ones differ by at most `β`. -/
def BiasAtMost (A : Matrix ι (Fin k₀) F2) (β : ℝ) : Prop :=
  ∀ x ≠ 0, |(#{i | (A *ᵥ x) i = 0} : ℝ) - #{i | (A *ᵥ x) i = 1}| ≤ β * Fintype.card ι

/-- A binary code of dimension `k₀` is balanced if its bias is at most `1 / k₀²`. -/
def Balanced (A : Matrix ι (Fin k₀) F2) : Prop := BiasAtMost A (1 / (k₀ : ℝ) ^ 2)

end Codes

/-- "Let `n` be large": the bound that the proof needs. -/
def Large (n : ℕ) : Prop := 25 * 10 ^ 6 ≤ Real.logb 2 n

/-! ## Reduced equations -/

/-- Reveal `k₀ - k` random positions of a system with rows `A` and errors `e`, and eliminate as many unknowns: write the rows
in a uniform basis `C` of the messages orthogonal to those revealed. Then sample `n` of the equations, with their errors.
(In the rare case that the revealed rows are dependent, there is no such `C`, and it is just uniform.) -/
def reducedSample {ι : Type} [Finite ι] [Nonempty ι] {k₀ : ℕ} (A : Matrix ι (Fin k₀) F2) (e : ι → F2) (k n : ℕ) :
    Law (Matrix (Fin n) (Fin k) F2 × Str n) := do
  let revealed ← unif (Fin (k₀ - k) → ι)
  let C ← (unif (Matrix (Fin k₀) (Fin k) F2)).cond fun C => code C = LinearMap.ker (A.submatrix revealed id).mulVecLin
  let J ← unif (Fin n → ι)
  return (A.submatrix J id * C, e ∘ J)

/-! ## The two problems -/

/-- A circuit of size `T` finds the secret of LPN, with `k` unknowns, `M` samples and noise of rate `μ`, with probability
at least `ε`. -/
def SolvesLPN (k M : ℕ) (μ : ℝ) (T : ℕ) (ε : ℝ) : Prop :=
  ∃ solve : Matrix (Fin M) (Fin k) F2 × Str M → Str k, HasCirc solve T ∧
    ε ≤ (lpn k M μ).planted.pr fun (sample, secret) => solve sample = secret

/-- A system of `L` equations in `k₀` unknowns: its rows and its right-hand sides. -/
abbrev System (L k₀ : ℕ) : Type := Matrix (Fin L) (Fin k₀) F2 × Str L

/-- The hints about a codeword: each revealed position, written as a unit vector, with the true symbol there. -/
def hints {L b : ℕ} (codeword : Str L) (revealed : Fin b → Fin L) : Fin b → Str L × F2 :=
  fun j => (Pi.single (revealed j) 1, codeword (revealed j))

/-- A circuit of size `T`, with random bits drawn from `coins`, solves decoding with hints. For every balanced system
and every `x` that violates at most `μ L` of its equations, it finds `x` with probability at least `1/2`, given the system
and the true symbols at `k₀ - k` independent uniform positions. -/
def DecodesWithHints {r : ℕ} (coins : Law (Str r)) (k k₀ L : ℕ) [NeZero L] (μ : ℝ) (T : ℕ) : Prop :=
  ∃ solve : System L k₀ × (Fin (k₀ - k) → Str L × F2) × Str r → Str k₀, HasCirc solve T ∧
    ∀ A y x, Balanced A → hammingDist (A *ᵥ x) y ≤ μ * L →
      (1 / 2 : ℝ) ≤ ((unif (Fin (k₀ - k) → Fin L)).prod coins).pr fun (revealed, bits) =>
        solve ((A, y), hints (A *ᵥ x) revealed, bits) = x

end RandomShortening
