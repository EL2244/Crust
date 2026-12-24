import TwoSource.Definitions
import Shared.Complexity.Definitions.PolyTime
import Shared.Cryptography.Definitions.Levels

/-!
# Two-source extractors with negligible error: the statements

None of the statements rests on an unproved assumption. `PolyTime f` says that one Turing machine computes `f` in time
polynomial in the length of its input. The machine is given the parameters in unary. In the range of each theorem they
are at most the lengths of the sources, so the time is polynomial in those. The division of natural numbers rounds down.
-/

noncomputable section

namespace TwoSource

open Complexity Filter Real

/-- **Theorem 1.1.** From min-entropy `k = 2 ^ (C √(log n · log log n))` on, an explicit two-source extractor outputs
`⌊0.9 k⌋` bits with error `2 ^ (-k ^ c)`. -/
def Extractor : Prop :=
  ∃ (C c : ℝ) (n₀ : ℕ) (Ext : ∀ n k : ℕ, BitString n → BitString n → BitString (9 * k / 10)),
    0 < C ∧ 0 < c ∧
    PolyTime (fun (⟨n, k, x, y⟩ : Σ n, ℕ × BitString n × BitString n) => List.ofFn (Ext n k x y)) ∧
    ∀ n k : ℕ, n₀ ≤ n → threshold C n ≤ k → k ≤ n →
      IsExtractor (Ext n k) k k (2 ^ (-(k : ℝ) ^ c))

/-- **The claim of the title.** An explicit two-source extractor has negligible error from some min-entropy
`k₀ = n ^ o(1)` on, and so at every power of `n`. -/
def NegligibleError : Prop :=
  ∃ (k₀ ε : ℕ → ℝ) (Ext : ∀ n k : ℕ, BitString n → BitString n → BitString (9 * k / 10)),
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, k₀ n ≤ (n : ℝ) ^ δ) ∧ Cryptography.Negligible ε ∧
    PolyTime (fun (⟨n, k, x, y⟩ : Σ n, ℕ × BitString n × BitString n) => List.ofFn (Ext n k x y)) ∧
    ∀ n k : ℕ, k₀ n ≤ k → k ≤ n → IsExtractor (Ext n k) k k (ε n)

/-- **Theorem 1.2.** In the same range, an explicit extractor with `⌊k / (τ + 3)⌋` bits of output withstands
`τ ≤ k ^ c` tamperings. -/
def NonMalleableExtractor : Prop :=
  ∃ (C c : ℝ) (n₀ : ℕ) (Ext : ∀ n k τ : ℕ, BitString n → BitString n → BitString (k / (τ + 3))),
    0 < C ∧ 0 < c ∧
    PolyTime (fun (⟨n, k, τ, x, y⟩ : Σ n, ℕ × ℕ × BitString n × BitString n) => List.ofFn (Ext n k τ x y)) ∧
    ∀ n k τ : ℕ, n₀ ≤ n → threshold C n ≤ k → k ≤ n → τ ≤ (k : ℝ) ^ c →
      IsNonMalleable (Ext n k τ) τ k (2 ^ (-(k : ℝ) ^ c))

/-- **Theorem 7.1.** For sources of different lengths, the threshold depends only on the length `n'` of the second.
The length `n` of the first asks for no more than polylogarithmic min-entropy. -/
def UnbalancedExtractor : Prop :=
  ∃ (C c : ℝ) (n₀ : ℕ) (Ext : ∀ n n' k _k' : ℕ, BitString n → BitString n' → BitString (9 * k / 10)),
    0 < C ∧ 0 < c ∧
    PolyTime (fun (⟨n, n', k, k', x, y⟩ : Σ n n', ℕ × ℕ × BitString n × BitString n') =>
      List.ofFn (Ext n n' k k' x y)) ∧
    ∀ n n' k k' : ℕ, n₀ ≤ n' → logb 2 n ^ C ≤ k' → threshold C n' ≤ k' → k' ≤ n' → k' ≤ k → k ≤ n →
      IsExtractor (Ext n n' k k') k k' (2 ^ (-(k' : ℝ) ^ c))

/-- **Theorem 7.6**, with `s` for the paper's `λ`. Each first source has at most `2 ^ s ^ c` bad second inputs `y`. For
every other `y`, the output is almost uniform over the randomness of the first source alone. -/
def ExtractorForMostStrings : Prop :=
  ∃ (c n₀ : ℕ) (Ext : ∀ n n' k _s : ℕ, BitString n → BitString n' → BitString (9 * k / 10)),
    0 < c ∧
    PolyTime (fun (⟨n, n', k, s, x, y⟩ : Σ n n', ℕ × ℕ × BitString n × BitString n') =>
      List.ofFn (Ext n n' k s x y)) ∧
    ∀ n n' k s : ℕ, n₀ ≤ n' → logb 2 n ≤ s → threshold 1 n' ≤ s → s ^ c ≤ n' → s ^ c ≤ k → k ≤ n →
      ∀ X : Law (BitString n), X.HasMinEntropy k →
        ∃ B : Finset (BitString n'), B.card ≤ 2 ^ s ^ c ∧ ∀ y ∉ B,
          Close (2⁻¹ ^ s) (X.map fun x => Ext n n' k s x y) (unif _)

/-- **Theorem 12.2.** The same under tampering. The copies `x j` may depend on the source `x₀` in any way, and their
second inputs `y j` are arbitrary. A tampered input that equals the original gives `none`, the paper's `same⋆`. -/
def NonMalleableForMostStrings : Prop :=
  ∃ (c n₀ : ℕ) (Ext : ∀ n n' r _s : ℕ, BitString n → BitString n' → BitString r),
    0 < c ∧
    PolyTime (fun (⟨n, n', r, s, x, y⟩ : Σ n n', ℕ × ℕ × BitString n × BitString n') =>
      List.ofFn (Ext n n' r s x y)) ∧
    ∀ n n' k r s τ : ℕ, n₀ ≤ n' → logb 2 n ≤ s → threshold 1 n' ≤ s → τ ≤ s → s ^ c ≤ n' →
      s ^ c + (τ + 2) * r ≤ k → k ≤ n →
      ∀ X : Law (BitString n × (Fin τ → BitString n)), (X.map Prod.fst).HasMinEntropy k →
        ∃ B : Finset (BitString n'), B.card ≤ 2 ^ s ^ c ∧ ∀ y₀ ∉ B, ∀ y : Fin τ → BitString n',
          X.UniformGiven (fun (x₀, _) => Ext n n' r s x₀ y₀)
            (fun (x₀, x) j => if (x j, y j) = (x₀, y₀) then none else some (Ext n n' r s (x j) (y j))) (2⁻¹ ^ s)

/-- **Remark 12.4.** The output of a non-malleable extractor has to shrink with the number of tamperings. -/
def OutputMustShrink : Prop :=
  ∀ (n m k τ : ℕ) (ε : ℝ) (Ext : BitString n → BitString n → BitString m),
    k ≤ n → τ < 2 ^ n → (τ + 1) * ε ≤ 1 / 2 → IsNonMalleable Ext τ k ε → (τ + 1) * m ≤ k + 1

end TwoSource
