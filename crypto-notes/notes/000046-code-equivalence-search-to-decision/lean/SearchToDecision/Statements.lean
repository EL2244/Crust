import SearchToDecision.Definitions

/-!
# What is proved

Throughout, `F` is a finite field with `q = card F` elements. They may be written as bits in any way (`Bits F`), as long as
distinct elements are distinct strings (`Faithful F`). The length of these strings is `len F`.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix
open Fintype (card)

/-! ## Fixed fields -/

/-- **Recognizing equivalent codes is as hard as finding the equivalence.** Fix a field with `q ≥ 5`, a rate `R` and a probability
`p < 1`. A distinguisher of polynomial size and noticeable advantage gives a solver of polynomial size with success probability
`p`, for codes of the same rate that are longer by a constant `z`. -/
def RecognizingIsAsHardAsFinding : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F], 5 ≤ card F → ∀ R p : ℝ, 0 < R → R < 1 → p < 1 →
    ∃ z : ℕ, ∀ d : ℕ, ∃ c : ℕ, ∀ᶠ n : ℕ in atTop,
      Distinguishable F n ⌊R * n⌋₊ (n ^ d) (1 / n ^ d) → Solvable F (n + z) ⌊R * (n + z)⌋₊ (n ^ c) p

/-- **Theorem 1.2 (polynomial loss).** Fix a field with `q ≥ 5` and a rate `R`. A distinguisher of size `S` and advantage `ε`
gives, for each `1 ≤ r ≤ √n`, a circuit of size `(S + n) (n/ε)^c (qn)^(3r)` that finds the equivalence with probability
`1 - 200 q^(-r)`, for codes whose dimension is larger by `y = y₀ + r` and whose length is larger by `2y`. -/
def PolynomialLoss : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F], 5 ≤ card F → ∀ R : ℝ, 0 < R → R < 1 →
    ∃ c y₀ n₀ : ℕ, ∀ n ≥ n₀, ∀ (S r : ℕ) (ε : ℝ), 0 < ε → 1 ≤ r → r ^ 2 ≤ n →
      let q : ℝ := card F
      let k := ⌊R * n⌋₊
      let y := y₀ + r
      Distinguishable F n k S ε →
        Solvable F (n + 2 * y) (k + y) ((S + n) * (n / ε) ^ c * (q * n) ^ (3 * r)) (1 - 200 / q ^ r)

/-- **Theorem 1.2, last sentence.** The solver uses the distinguisher only as a subroutine. -/
def PolynomialLossIsBlackBox : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F], 5 ≤ card F → ∀ R : ℝ, 0 < R → R < 1 →
    ∃ c y₀ n₀ : ℕ, ∀ n ≥ n₀, ∀ (r : ℕ) (ε : ℝ), 0 < ε → 1 ≤ r → r ^ 2 ≤ n →
      let q : ℝ := card F
      let k := ⌊R * n⌋₊
      let y := y₀ + r
      BlackBoxReduction F n k ε (n + 2 * y) (k + y) ((n / ε) ^ c * (q * n) ^ (3 * r)) (1 - 200 / q ^ r)

/-- **Corollary 1.3.** Over a fixed field and at a fixed rate, the three assumptions are equivalent. -/
def SameAssumption : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F], 5 ≤ card F → ∀ R p : ℝ, 0 < R → R < 1 → 0 < p → p < 1 →
    (SearchIsHard F R p ↔ DecisionIsHard F R) ∧ (SearchIsStronglyHard F R ↔ DecisionIsHard F R)

/-! ## The short reduction, at rate 1/2 -/

/-- The success probability of the short reduction, when it guesses `2t` columns. -/
def shortSuccess (q : ℝ) (n t : ℕ) (ε : ℝ) : ℝ :=
  1 - 2 / q ^ ((n + 1) / 2 - t) - 1024 * (n + 1) ^ 4 / (q ^ t * ε ^ 2) - 2 * (n + 1) ^ 2 * Real.exp (-n)

/-- **Theorem 2.1 (the short reduction).** A distinguisher at length `n` gives a solver at length `n + 2t + 1`, at the cost
`(2qn)^(2t)` of guessing `2t` columns. Here `k' = ⌈n/2⌉`. -/
def ShortReduction : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F], 5 ≤ card F → ∃ c : ℕ, ∀ (n t S : ℕ) (ε : ℝ),
    let q : ℝ := card F
    let k' := (n + 1) / 2
    let n' := n + 2 * t + 1
    3 ≤ n → 1 ≤ t → t < k' → 8 / q ^ (k' / 2) ≤ ε → ε ≤ 1 → Distinguishable F n (n / 2) S ε →
      Solvable F n' (n' / 2) ((2 * q * n) ^ (2 * t) / ε ^ 2 * n ^ c * (S + 1)) (shortSuccess q n t ε)

/-- The short reduction, too, uses the distinguisher only as a subroutine, and one exponent `c` serves for all fields. -/
def ShortReductionIsBlackBox : Prop :=
  ∃ c : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F], 5 ≤ card F → ∀ (n t : ℕ) (ε : ℝ),
    let q : ℝ := card F
    let k' := (n + 1) / 2
    let n' := n + 2 * t + 1
    3 ≤ n → 1 ≤ t → t < k' → 8 / q ^ (k' / 2) ≤ ε → ε ≤ 1 →
      BlackBoxReduction F n (n / 2) ε n' (n' / 2) ((2 * q * n) ^ (2 * t) / ε ^ 2 * (n + q + len F) ^ c)
        (shortSuccess q n t ε)

/-- **Fields of size about `n`** (Section 2.3). If `q` and `n` are polynomially related, the short reduction is polynomial.
It gives success probability 0.99, for codes that are longer by a constant. -/
def PolynomialForLargeFields : Prop :=
  ∀ d : ℕ, ∃ c t : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F],
    n ≤ card F ^ d → card F ≤ n ^ d → len F ≤ n ^ d → Distinguishable F n (n / 2) (n ^ d) (1 / n ^ d) →
      Solvable F (n + 2 * t + 1) ((n + 2 * t + 1) / 2) (n ^ c) (99 / 100)

/-- **Lemma 5.1 (averaging over subcodes).** Let `φ` be unchanged by invertible row operations, and let `Φ(A, B)` be the mean
of `φ` at `QB` stacked on `A`, over the `t × 2t` matrices `Q` of rank `t`. Then `Φ` has the same mean as `φ`, and its variance is
at most `2 q^(-t)` times that of `φ`. -/
def AveragingOverSubcodes : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (t a m : ℕ) (φ : Matrix (Fin t ⊕ Fin a) (Fin m) F → ℝ),
    (∀ (S : Matrix (Fin t ⊕ Fin a) (Fin t ⊕ Fin a) F) Y, IsUnit S → φ (S * Y) = φ Y) →
    let Φ : Matrix (Fin a) (Fin m) F × Matrix (Fin (2 * t)) (Fin m) F → ℝ := fun (A, B) =>
      ((unif (Matrix (Fin t) (Fin (2 * t)) F)).cond fun Q => Q.rank = t).ex fun Q => φ (fromRows (Q * B) A)
    (unif _).ex Φ = (unif _).ex φ ∧ (unif _).variance Φ ≤ 2 / (card F : ℝ) ^ t * (unif _).variance φ

end SearchToDecision
