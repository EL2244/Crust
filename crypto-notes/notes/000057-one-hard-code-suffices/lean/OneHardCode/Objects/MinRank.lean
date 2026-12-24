import OneHardCode.Rules.Hiding

/-! # MinRank: what Step 1 builds, and what it proves -/

noncomputable section
namespace OneHardCode
open Complexity Filter Fintype

/-- Matrices with `l` index bits. -/
abbrev Square (l : ℕ) : Type := Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) F2

/-- The inverse of the hardness `2 ^ N ^ (1 + e)`, which is slightly beyond every polynomial in `2 ^ N`. -/
def beyondPolynomial (e : ℝ) (N : ℕ) : ℝ := 2 ^ (-(N : ℝ) ^ (1 + e))

/-- Any matrix can be hidden as a combination of `K` public matrices plus a matrix of rank at most `r`. -/
def MatrixPad (l K r : ℕ) (ε : ℝ) : Prop :=
  Hides ε fun (U : Square l) (A : Fin K → Square l) => ∃ s, (U + codeword A s).rank ≤ r

/-- **Pads on single matrices.** Noise of relative rank `2 ^ (-g)` needs only `2 ^ (g · polylog N)` public matrices. -/
def MatrixPads : Prop :=
  ∃ (ξ : ℕ) (e : ℝ), 0 < e ∧ ∀ c : ℕ, ∀ᶠ N : ℕ in atTop, ∀ l g, N ≤ Nat.log 2 N ^ c * g → g ≤ l → l ≤ N →
    MatrixPad l (2 ^ (Nat.log 2 N ^ ξ * g)) (2 ^ (l - g)) (beyondPolynomial e N)

/-- Support learning is hard: for uniform public matrices `A k` of shape `m × b`, the noisy codewords `A(s j) + X * Q j` look
uniform. With one index `j` this is MinRank. -/
def SupportLearning (m b K r v : Type) [Fintype m] [Fintype b] [Fintype K] [Fintype r] [Fintype v] (ε : ℝ) : Prop :=
  Pseudorandom ε ((unif (K → Matrix m b F2)).prod (unif ((v → K → F2) × Matrix m r F2 × (v → Matrix r b F2))))
    (fun p => p.1) fun p j => codeword p.1 (p.2.1 j) + p.2.2.1 * p.2.2.2 j

/-- **The conclusion of Step 1.** Support learning is hard, slightly beyond every polynomial, whenever the number of public matrices
exceeds `mv / r` and `mb / r²` by a polynomial factor. -/
def MinRankIsHard : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ C : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ (m b K r v : Type) [Fintype m] [Fintype b] [Fintype K] [Fintype r] [Fintype v],
      card m ≤ 2 ^ (C * N) → card b ≤ 2 ^ (C * N) → card K ≤ 2 ^ (C * N) → card v ≤ 2 ^ (C * N) →
      2 ^ N ≤ card r → 2 * card r ≤ card m →
      2 ^ N * card m * card v ≤ card K * card r → 2 ^ N * card m * card b ≤ card K * card r ^ 2 →
      SupportLearning m b K r v (beyondPolynomial e N)

end OneHardCode
