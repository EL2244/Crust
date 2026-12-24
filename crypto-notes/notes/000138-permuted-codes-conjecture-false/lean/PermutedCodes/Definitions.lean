import Shared.Algebra.Codes.Defs
import Shared.Cryptography.Definitions.Algorithms

/-!
# Permuted codes and permuted puzzles

The distributions, the tests that try to recognize them, and the conjectures that no test does. The alphabet `K` is a
finite field. A matrix with `Q` rows and `N` columns is a function `Fin Q → Fin N → K`, and its rows are the samples.
-/

noncomputable section

namespace PermutedCodes

open Complexity Cryptography Equiv

variable {K : Type} [Field K] [Fintype K] {N Q : ℕ}

/-! ## The disguise -/

/-- With probability `η`, the symbol `a` is replaced by a fresh uniform symbol. -/
def resample (η : ℝ) (a : K) : Law K := (coin η).bind fun hit => if hit then unif K else .pure a

/-- The words `c t`, with their positions shuffled by `σ`, the alphabet at position `i` relabeled by `π i`, and every entry
independently resampled with probability `η`. -/
def disguise (η : ℝ) (σ : Perm (Fin N)) (π : Fin N → Perm K) (c : Fin Q → Fin N → K) : Law (Fin Q → Fin N → K) :=
  Law.pi fun t => Law.pi fun i => resample η (π i (c t (σ i)))

/-- **Definition 1.1.** The permuted code distribution: `Q` uniform codewords, disguised with one uniform key. -/
def permutedCode (C : LinearCode K (Fin N)) (η : ℝ) (Q : ℕ) : Law (Fin Q → Fin N → K) := do
  let σ ← unif (Perm (Fin N))
  let π ← unif (Fin N → Perm K)
  let c ← unif (Fin Q → C)
  disguise η σ π fun t => c t

/-! ## Tests -/

/-- The input of a test is a matrix with its dimensions. It is told nothing about the code or the noise rate. -/
abbrev Input (K : Type) := Σ Q N : ℕ, Fin Q → Fin N → K

/-- A deterministic test. -/
abbrev Test (K : Type) := Input K → Bool

/-- The advantage of `A` in telling a matrix drawn from `μ` from a uniform one. -/
def Adv (A : Test K) (μ : Law (Fin Q → Fin N → K)) : ℝ :=
  μ.pr (fun Y => A ⟨Q, N, Y⟩) - (unif (Fin Q → Fin N → K)).pr (fun Y => A ⟨Q, N, Y⟩)

/-! ## Codes -/

open Classical in
/-- The least weight of a nonzero parity check. -/
def dualDistance (C : LinearCode K (Fin N)) : ℕ∞ := C.dual.minDist

/-- A code of positive length `N n` for each value `n` of the security parameter. -/
structure CodeFamily (K : Type) [Field K] where
  N : ℕ → ℕ
  N_ne_zero : ∀ n, N n ≠ 0
  code : ∀ n, LinearCode K (Fin (N n))

instance (C : CodeFamily K) (n : ℕ) : NeZero (C.N n) := ⟨C.N_ne_zero n⟩

/-- Given `n` in unary, a Turing machine writes down the length and a generator matrix in polynomial time. -/
def CodeFamily.Explicit [Coded K] (C : CodeFamily K) : Prop :=
  PolyTime C.N ∧ ∃ G : ∀ n, Matrix (Fin (C.code n).dim) (Fin (C.N n)) K,
    PolyTime G ∧ ∀ n, C.code n = LinearCode.ofGenerator (G n)

/-- **Conjecture 1.2**, for one fixed alphabet `K` and one noise rate `η > 0`. Since it is going to be refuted, we state only
a special case: the codes are explicit (and so of polynomial length), their dual distance is at least `n`, the number of
samples is a power of `n`, and the test is deterministic. -/
def PermutedCodesConjecture (K : Type) [Field K] [Fintype K] [Coded K] (η : ℝ) : Prop :=
  ∀ C : CodeFamily K, C.Explicit → (∀ n : ℕ, n ≤ dualDistance (C.code n)) →
    ∀ (d : ℕ) (A : Test K), PolyTime A → Negligible fun n => Adv A (permutedCode (C.code n) η (n ^ d))

/-! ## Permuted puzzles -/

section Puzzles

variable [NeZero N]

/-- The images under `π` of the pairs `(i, c i)`, at `w` independent uniform positions `i`. -/
def reveal (π : Perm (Fin N × K)) (w : ℕ) (c : Fin N → K) : Law (Fin w → Fin N × K) :=
  (unif (Fin w → Fin N)).map fun i s => π (i s, c (i s))

/-- **Definition 10.1.** The permuted puzzle: `Q` samples, each of which reveals `w` pairs of a uniform codeword. -/
def puzzle (C : LinearCode K (Fin N)) (w Q : ℕ) : Law (Fin Q → Fin w → Fin N × K) := do
  let π ← unif (Perm (Fin N × K))
  Law.pi fun _ => do
    let c ← unif C
    reveal π w c

/-- **Definition 10.1**, second form. Each sample also shows one pair `(i₀, c i₀)` in the clear, and that symbol is replaced
by a uniform one before the other pairs are revealed. -/
def hintedPuzzle (C : LinearCode K (Fin N)) (w Q : ℕ) : Law (Fin Q → (Fin N × K) × (Fin w → Fin N × K)) := do
  let π ← unif (Perm (Fin N × K))
  Law.pi fun _ => do
    let c ← unif C
    let i₀ ← unif (Fin N)
    let a ← unif K
    let pairs ← reveal π w (Function.update c.1 i₀ a)
    pure ((i₀, c.1 i₀), pairs)

end Puzzles

/-- The general permuted puzzles conjecture in the form of Christ et al., for a fixed alphabet, explicit codes and
`w = N / 2`. It is a special case of theirs if their "polynomially growing" alphabet may be constant (see Section 10 of the
paper). The code `⊤` consists of all words. -/
def PuzzlesConjecture (K : Type) [Field K] [Fintype K] [Coded K] : Prop :=
  ∀ C : CodeFamily K, C.Explicit → (∀ n : ℕ, n ≤ dualDistance (C.code n)) → ∀ d : ℕ,
    UniformlyIndistinguishable (fun n => puzzle (C.code n) (C.N n / 2) (n ^ d)) (fun n => puzzle ⊤ (C.N n / 2) (n ^ d))

/-- The same case of the original conjecture of Boyle, Holmgren, Ma and Weiss, which does allow a fixed alphabet. -/
def HintedPuzzlesConjecture (K : Type) [Field K] [Fintype K] [Coded K] : Prop :=
  ∀ C : CodeFamily K, C.Explicit → (∀ n : ℕ, n ≤ dualDistance (C.code n)) → ∀ d : ℕ,
    UniformlyIndistinguishable (fun n => hintedPuzzle (C.code n) (C.N n / 2) (n ^ d))
      (fun n => hintedPuzzle ⊤ (C.N n / 2) (n ^ d))

end PermutedCodes
