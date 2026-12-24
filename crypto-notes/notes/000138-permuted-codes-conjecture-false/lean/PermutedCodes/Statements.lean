import PermutedCodes.Definitions
import PermutedCodes.AGCodes
import PermutedCodes.Algorithm
import Shared.Probability.Entropy.Definitions

/-!
# What is proved

Nothing is assumed. "For the field with `q` elements" is written as "for every field `K` with `q` elements, however its
elements are coded". `PolyTime` means polynomial time on a deterministic Turing machine.
-/

noncomputable section

namespace PermutedCodes

open Complexity Cryptography Filter Topology Matrix
open Real (logb)

/-! ## The counterexample -/

/-- **Theorem 1.3.** An explicit family of AG codes over `F₆₄` has dual distance above `N / 56`, and yet a polynomial-time
test recognizes `7 log₂ N` of its disguised words at noise rate `1 / 200`. The test is the one that the paper prints, but
the refutation can be read without knowing what it does. -/
def Counterexample : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [Coded K], Fintype.card K = 64 →
    let A : Test K := Algorithm.test K
    ∃ C : CodeFamily K, C.Explicit ∧ PolyTime A ∧ (∀ n, IsAGCode (17 / 56) (C.code n)) ∧
      (∀ n ≥ 1, 56 * n ≤ C.N n ∧ C.N n ≤ 448 * n ∧ (C.N n / 56 : ℕ) < dualDistance (C.code n)) ∧
      ∀ Q : ℕ → ℕ, (∀ᶠ n in atTop, 7 * logb 2 (C.N n) ≤ Q n) →
        Tendsto (fun n => Adv A (permutedCode (C.code n) (1 / 200) (Q n))) atTop (𝓝 1)

open Algorithm in
/-- **Sections 2.4 and 7.3.** The linear system of that test has "some `N¹⁹` unknowns": at least that many, and `O(N²⁰)`.
It has `O(N¹⁶)` equations. -/
def SizeOfTheSystem : Prop :=
  (∀ᶠ N in atTop, N ^ 19 ≤ (unknowns (rows N)).card) ∧
  (∃ c : ℕ, ∀ᶠ N in atTop, (unknowns (rows N)).card ≤ c * N ^ 20) ∧
  ∃ c : ℕ, ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = 64 →
    ∀ (N : ℕ) (y : Fin N → Fin (rows N) → K), (equations y).card ≤ c * N ^ 16

/-- The binary images of a family, in one fixed basis. -/
abbrev CodeFamily.inBits {K : Type} [Field K] [Algebra (ZMod 2) K] {b : ℕ} [NeZero b] (C : CodeFamily K)
    (B : Module.Basis (Fin b) (ZMod 2) K) : CodeFamily (ZMod 2) :=
  ⟨fun n => C.N n * b, fun n => mul_ne_zero (C.N_ne_zero n) (NeZero.ne b), fun n => binaryImage (fun _ => B) (C.code n)⟩

/-- **Corollary 8.2.** The same, with other constants, for binary codes: AG codes over `F₆₄` with each symbol written as six
bits. -/
def BinaryCounterexample : Prop :=
  ∃ (C : CodeFamily (ZMod 2)) (A : Test (ZMod 2)), C.Explicit ∧ PolyTime A ∧
    (∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod 2) K) (B : Module.Basis (Fin 6) (ZMod 2) K) (D : CodeFamily K),
      C = D.inBits B ∧ ∀ n, IsAGCode (17 / 56) (D.code n)) ∧
    (∀ n ≥ 1, 336 * n ≤ C.N n ∧ C.N n ≤ 2688 * n ∧ (C.N n / 336 : ℕ) < dualDistance (C.code n)) ∧
    ∃ η > 0, ∃ k : ℕ, ∀ Q : ℕ → ℕ, (∀ᶠ n in atTop, k * logb 2 (C.N n) ≤ Q n) →
      Tendsto (fun n => Adv A (permutedCode (C.code n) η (Q n))) atTop (𝓝 1)

/-- **The general permuted codes conjecture is false:** over `F₆₄` at noise rate `1 / 200`, over `F₂` at some positive rate,
and at every rate below 1 over some fixed field. -/
def ConjectureIsFalse : Prop :=
  (∀ (K : Type) [Field K] [Fintype K] [Coded K], Fintype.card K = 64 → ¬ PermutedCodesConjecture K (1 / 200)) ∧
  (∃ η > 0, ¬ PermutedCodesConjecture (ZMod 2) η) ∧
  ∀ η ∈ Set.Ico (0 : ℝ) 1, ∃ b ≥ 1,
    ∀ (K : Type) [Field K] [Fintype K] [Coded K], Fintype.card K = 2 ^ b → ¬ PermutedCodesConjecture K η

/-- **Proposition 7.1.** The codes behind all the counterexamples, with `J` the first of `ℓ, ℓ², …` that is at least `n`.
The proof builds the curves of Garcia and Stichtenoth, and an algorithm for a generator matrix. -/
def TowerCodes : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [Coded K] (ℓ : ℕ), (∃ e ≥ 3, ℓ = 2 ^ e) → Fintype.card K = ℓ ^ 2 →
    ∃ C : CodeFamily K, C.Explicit ∧ ∀ n,
      let J : ℕ := ℓ ^ max 1 (Nat.clog ℓ n)
      C.N n = (ℓ ^ 2 - ℓ) * J ∧ C.code n ≠ ⊤ ∧ J < dualDistance (C.code n) ∧
      ∃ X : Curve K (C.N n), 0 ≤ X.G ∧ deg X.G = (2 * ℓ + 1) * J ∧ (C.code n : Set (Fin (C.N n) → K)) = X.code

/-! ## All AG codes, at a low noise rate -/

/-- From `k log₂ N` or more samples, at any noise rate up to `η₀`, the test `A` recognizes `C` with advantage `1 - ε`.
It does so on average, and also for every fixed key and every fixed choice of codewords. -/
def Recognizes {K : Type} [Field K] [Fintype K] {N : ℕ} (A : Test K) (C : LinearCode K (Fin N)) (η₀ : ℝ) (k : ℕ) (ε : ℝ) :
    Prop :=
  ∀ η ∈ Set.Icc 0 η₀, ∀ Q : ℕ, k * logb 2 N ≤ Q →
    1 - ε ≤ Adv A (permutedCode C η Q) ∧
    ∀ σ π (c : Fin Q → Fin N → K), (∀ t, c t ∈ C) → 1 - ε ≤ Adv A (disguise η σ π c)

/-- **Theorem 8.1(a).** One test recognizes all `(q, κ)`-AG codes. -/
def AllAGCodes : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [Coded K], ∀ κ ∈ Set.Ico (0 : ℝ) 1,
    ∃ η₀ > 0, ∃ (k : ℕ) (c : ℝ) (A : Test K), PolyTime A ∧
      ∀ N ≥ 2, ∀ C : LinearCode K (Fin N), IsAGCode κ C → Recognizes A C η₀ k (c / logb 2 N)

/-- **Theorem 8.1(b).** One test recognizes all their binary images. -/
def AllBinaryImages : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K] (b : ℕ), Fintype.card K = 2 ^ b → ∀ κ ∈ Set.Ico (0 : ℝ) 1,
    ∃ η₀ > 0, ∃ (k : ℕ) (c : ℝ) (A : Test (ZMod 2)), PolyTime A ∧
      ∀ N ≥ 2, ∀ (C : LinearCode K (Fin N)) (B : Fin N → Module.Basis (Fin b) (ZMod 2) K), IsAGCode κ C →
        Recognizes A (binaryImage B C) η₀ k (c / logb 2 N)

/-- The transpose of `Π M + E`, where `Π` permutes the rows by `σ` and `E` has independent Bernoulli entries of mean `p`. -/
def noisyKey {N Q : ℕ} (p : ℝ) (σ : Equiv.Perm (Fin N)) (M : Matrix (Fin N) (Fin Q) (ZMod 2)) :
    Law (Fin Q → Fin N → ZMod 2) :=
  ((bernoulliBits (Fin N) p).iid (Fin Q)).map fun E t i => M (σ i) t + E t i

/-- **Corollary 8.3.** If the columns of `M` span a binary image of an AG code, then `Π M S + E` is not pseudorandom,
whatever the permutation `Π` and the matrix `S` are. -/
def NoisyMcElieceKeys : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K] (b : ℕ), Fintype.card K = 2 ^ b → ∀ κ ∈ Set.Ico (0 : ℝ) 1,
    ∃ η₀ > 0, ∃ (k : ℕ) (c : ℝ) (A : Test (ZMod 2)), PolyTime A ∧
      ∀ N ≥ 2, ∀ (C : LinearCode K (Fin N)) (B : Fin N → Module.Basis (Fin b) (ZMod 2) K), IsAGCode κ C →
        ∀ (d Q : ℕ) (M : Matrix (Fin (N * b)) (Fin d) (ZMod 2)),
          LinearCode.ofGenerator Mᵀ = binaryImage B C → k * logb 2 (N * b) ≤ Q →
            ∀ (σ : Equiv.Perm (Fin (N * b))) (S : Matrix (Fin d) (Fin Q) (ZMod 2)), ∀ η ∈ Set.Icc (0 : ℝ) η₀,
              (1 : ℝ) - c / logb 2 N ≤ Adv A (noisyKey (η / 2) σ (M * S))

/-! ## Every constant noise rate -/

/-- The ratio `ρ` of degree to multiplicity, for noise rates up to `1 - 1 / k`. -/
def rho (k : ℕ) : ℕ := (16 * k) ^ (2 * k)

/-- The least power of two that is at least `8 ρ`. -/
def ell (k : ℕ) : ℕ := 2 ^ Nat.clog 2 (8 * rho k)

/-- The bounds of Theorem 9.1. At every noise rate up to `1 - 1 / k`, the test `B` has inverse polynomial advantage from
logarithmically many samples, and `B'` has advantage close to 1 from polynomially many. -/
def HeavyNoiseBounds {K : Type} [Field K] [Fintype K] {N : ℕ} (k : ℕ) (B B' : Test K) (C : LinearCode K (Fin N)) : Prop :=
  let T : ℕ := ⌈2 * logb 2 N⌉₊
  let Δ : ℕ := Nat.clog 2 (k ^ 2)
  let q : ℕ := Fintype.card K
  k ^ T ≤ k * N ^ Δ ∧ ∀ η ∈ Set.Icc (0 : ℝ) (1 - 1 / k),
    (∀ Q ≥ T, 1 / (2 * k * N ^ Δ) ≤ (1 - η) ^ T / 2 ∧ (1 - η) ^ T / 2 ≤ Adv B (permutedCode C η Q)) ∧
    ∀ Q ≥ T ^ 2 * k ^ T, 1 - 1 / N - T * (T * Real.log q + 1) * q.factorial ^ 2 / N ≤ Adv B' (permutedCode C η Q)

/-- **Theorem 9.1.** AG codes that are counterexamples for noise rates up to `1 - 1 / k`. -/
def EveryNoiseRate : Prop :=
  ∀ k ≥ 2, ∀ (K : Type) [Field K] [Fintype K] [Coded K], Fintype.card K = ell k ^ 2 →
    ∃ (C : CodeFamily K) (B B' : Test K) (N₀ : ℕ), C.Explicit ∧ PolyTime B ∧ PolyTime B' ∧
      (∀ n, IsAGCode (1 / (2 * rho k)) (C.code n)) ∧
      (∀ n ≥ 1, n ≤ C.N n ∧ C.N n ≤ ell k ^ 3 * n ∧ n < dualDistance (C.code n)) ∧
      ∀ n, N₀ ≤ C.N n → HeavyNoiseBounds k B B' (C.code n)

/-- **Remark 9.5.** Over a large enough field, the same bounds hold for all long AG codes with `G ≥ 0` of low degree. -/
def HeavyNoiseAllCodes : Prop :=
  ∀ k ≥ 2, ∀ (K : Type) [Field K] [Fintype K] [Coded K], 64 * rho k ^ 2 ≤ Fintype.card K →
    ∃ (B B' : Test K) (N₀ : ℕ), PolyTime B ∧ PolyTime B' ∧
      ∀ N ≥ N₀, ∀ X : Curve K N, 0 ≤ X.G → 2 * rho k * deg X.G ≤ N →
        ∀ C : LinearCode K (Fin N), (C : Set (Fin N → K)) ⊆ X.code → HeavyNoiseBounds k B B' C

/-! ## Permuted puzzles -/

/-- **Corollary 10.2.** A probabilistic polynomial-time algorithm `D` tells the puzzles of an explicit code from those of
the code of all words, if a sample reveals between `δ N` and `N` pairs. In the second form it ignores the hints. -/
def PuzzleDistinguisher : Prop :=
  ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, 72 / δ ^ 2 ≤ k →
    ∀ (K : Type) [Field K] [Fintype K] [Coded K], Fintype.card K = ell k ^ 2 →
      ∃ C : CodeFamily K, C.Explicit ∧ (∀ n ≥ 1, n ≤ C.N n ∧ C.N n ≤ ell k ^ 3 * n ∧ n < dualDistance (C.code n)) ∧
        ∀ w : ℕ → ℕ, (∀ n ≥ 1, δ * C.N n ≤ w n ∧ w n ≤ C.N n) →
          ∃ (d : ℕ) (D : (Σ Q w N : ℕ, Fin Q → Fin w → Fin N × K) → Law F2), Samplable D ∧
          Tendsto (fun n => advantage (fun Y => D ⟨n ^ d, w n, C.N n, Y⟩)
            (puzzle (C.code n) (w n) (n ^ d)) (puzzle ⊤ (w n) (n ^ d))) atTop (𝓝 1) ∧
          Tendsto (fun n => advantage (fun Y => D ⟨n ^ d, w n, C.N n, fun t => (Y t).2⟩)
            (hintedPuzzle (C.code n) (w n) (n ^ d)) (hintedPuzzle ⊤ (w n) (n ^ d))) atTop (𝓝 1)

/-- **The general permuted puzzles conjecture is false** over some fixed field. So is the version of Christ et al., if it is
read as allowing a fixed field. -/
def PuzzlesConjectureIsFalse : Prop :=
  ∃ b ≥ 1, ∀ (K : Type) [Field K] [Fintype K] [Coded K], Fintype.card K = 2 ^ b →
    ¬ PuzzlesConjecture K ∧ ¬ HintedPuzzlesConjecture K

/-! ## Reed–Solomon codes written in bits -/

/-- In time `N ^ O(log N)`, one test recognizes the subcodes of the binary images of all Reed–Solomon codes of degree `q ^ α`
on the nonzero points of a field with `q = 2 ^ b` elements, at noise rates up to `η₀`. -/
def RecognizesReedSolomon (α η₀ : ℝ) : Prop :=
  ∃ (k : ℕ) (c : ℝ) (R : Test (ZMod 2)), PolyTimeIn (fun ⟨_, N, _⟩ => N ^ Nat.log 2 N) R ∧
    ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K] (N b : ℕ) (x : Fin N ≃ Kˣ)
      (B : Fin N → Module.Basis (Fin b) (ZMod 2) K),
      ∀ C ≤ binaryImage B (LinearCode.reedSolomon (fun i => (x i : K)) (⌊(Fintype.card K : ℝ) ^ α⌋₊ + 1)),
        ∀ η ∈ Set.Icc 0 η₀, ∀ Q ≥ k * b, 1 - c / b ^ 2 ≤ Adv R (permutedCode C η Q)

/-- **Theorem 11.1,** and the case of it that covers raw Reed–Solomon codes. -/
def ReedSolomonInBits : Prop :=
  (∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ η₀ ∈ Set.Ioo (0 : ℝ) 1, 2 * binaryEntropy (η₀ / 2) < 1 - α → RecognizesReedSolomon α η₀) ∧
  RecognizesReedSolomon (1 / 2) (1 / 12)

/-! ## Why the conjecture was plausible -/

/-- Fewer entries than the dual distance are jointly uniform, so none of the tests above can work by looking at a few. -/
def FewEntriesAreUniform : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (N Q d : ℕ) (C : LinearCode K (Fin N)) (η : ℝ), d < dualDistance C →
    ((permutedCode C η Q).map Function.uncurry).KWiseUniform d

end PermutedCodes
