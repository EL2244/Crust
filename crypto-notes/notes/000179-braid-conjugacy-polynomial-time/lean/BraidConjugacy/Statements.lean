import BraidConjugacy.Definitions

/-!
# What is proved

Each algorithm is a single Turing machine for all numbers of strands: `n` is part of its input, and one polynomial
bounds its time. It returns a conjugator, or `none` if there is no conjugator. Nothing is assumed.
-/

noncomputable section

namespace BraidConjugacy

open Complexity

/-- **Theorem 1.1.** One can decide whether two braids are conjugate, and if so write out a conjugating word, in time
polynomial in the number of strands and the lengths of the words. -/
def ConjugacyInPolynomialTime : Prop :=
  ∃ solve : (input : Σ n, BraidWord n × BraidWord n) → Option (BraidWord input.1), PolyTime solve ∧
    ∀ (n : ℕ) (f f' : BraidWord n),
      match solve ⟨n, f, f'⟩ with
      | some φ => φ.value * f.value * φ.value⁻¹ = f'.value
      | none => ¬ IsConj f.value f'.value

/-- In particular, conjugate braids have a conjugator of polynomial length. -/
def ShortConjugators : Prop :=
  ∃ c : ℕ, ∀ (n : ℕ) (f f' : BraidWord n), IsConj f.value f'.value →
    ∃ φ : BraidWord n, φ.value * f.value * φ.value⁻¹ = f'.value ∧ φ.length ≤ (n + f.length + f'.length) ^ c

/-- **Theorem 6.1**, for tuples of words in the Artin generators. One can decide in polynomial time whether two tuples
are simultaneously conjugate, and if so find a straight-line program for a conjugator. The paper's theorem is more
general: its input may consist of extended words. -/
def SimultaneousConjugacyInPolynomialTime : Prop :=
  ∃ solve : (input : Σ n, TuplePair n) → Option (Program (Fin (input.1 - 1) × Bool)), PolyTime solve ∧
    ∀ (n : ℕ) (L : TuplePair n),
      match solve ⟨n, L⟩ with
      | some φ => IsConjugator (BraidWord.value φ.word) L
      | none => ∀ φ : BraidGroup n, ¬ IsConjugator φ L

/-- **Proposition 6.2.** For tuples the conjugator has to be compressed, and writing twists in binary is not enough:
there are conjugate pairs `(f, h)` and `(f, h')` of words of length `O(n)` for which every conjugating extended word has
size `exp(Ω(√(n log n)))`. -/
def PairsWithOnlyLongConjugators : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C n₀ : ℕ, ∀ n ≥ n₀, ∃ f h h' : BraidWord n,
    f.length + h.length + h'.length ≤ C * n ∧
    (∃ φ : BraidGroup n, IsConjugator φ [(f, f), (h, h')]) ∧
    ∀ φ : ExtendedWord n, IsConjugator φ.value [(f, f), (h, h')] → Real.exp (c * √(n * Real.log n)) ≤ φ.size

/-- A conjugating word for two tuples can be written out in time polynomial in the input and in the quantity `T`.
The algorithm is not told this quantity, and within the same time it rejects tuples that are not conjugate. -/
def WordsInTimePolynomialIn (T : ∀ {n}, TuplePair n → ℕ) : Prop :=
  ∃ solve : (input : Σ n, TuplePair n) → Option (BraidWord input.1), PolyTimeIn (fun input => T input.2) solve ∧
    ∀ (n : ℕ) (L : TuplePair n),
      match solve ⟨n, L⟩ with
      | some φ => IsConjugator φ.value L
      | none => ∀ φ : BraidGroup n, ¬ IsConjugator φ L

/-- **Theorem 6.3(a).** If two tuples have a short conjugator, then a short one can be found quickly. -/
def TimePolynomialInShortestConjugator : Prop := WordsInTimePolynomialIn shortestConjugator

/-- **Theorem 6.3(b).** Only permutations of large order can make the conjugator long. -/
def TimePolynomialInLargestOrder : Prop := WordsInTimePolynomialIn largestOrder

/-- **Landau's bound** on the largest order. -/
def LandauBound : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (L : TuplePair n), largestOrder L ≤ Real.exp (C * √(n * Real.log n))

/-- By the last two results, conjugate tuples have a conjugating word of length `exp(O(√(n log n)))` times a polynomial
in `n`, the number of pairs and the length `ℓ` of the words. So the pairs of Proposition 6.2 are the worst case, up to
the constant in the exponent. -/
def NoLongerConjugators : Prop :=
  ∃ (C : ℝ) (c : ℕ), ∀ (n ℓ : ℕ) (L : TuplePair n), (∀ f ∈ L, f.1.length ≤ ℓ ∧ f.2.length ≤ ℓ) →
    (∃ φ : BraidGroup n, IsConjugator φ L) → ∃ φ : BraidWord n, IsConjugator φ.value L ∧
      φ.length ≤ (n + L.length + ℓ + 2 : ℝ) ^ c * Real.exp (C * √(n * Real.log n))

end BraidConjugacy
