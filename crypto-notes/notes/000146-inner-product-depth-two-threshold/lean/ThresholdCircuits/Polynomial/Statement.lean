import ThresholdCircuits.Statements

/-!
# The auxiliary polynomial

The link between the theorem on crossings and the lower bounds. It is a polynomial `F` in the entries of an operator on
two wires. It is bounded, it does not vanish at the crossing, and it has low degree in the direction of every thin
operator.
-/

noncomputable section

namespace ThresholdCircuits

open Filter

/-- The contents of the two wires. The upper wire carries `n` bits, and `k` more that index a block of size `t = 2 ^ k`.
The lower wire carries `n` bits. -/
abbrev TwoWires (n k : ℕ) : Type := (Bits n × Bits k) × Bits n

/-- The permutation matrix that exchanges the two strings of `n` bits and keeps the other `k` bits. -/
def swapMatrix (n k : ℕ) : Matrix (TwoWires n k) (TwoWires n k) ℂ :=
  .of fun i j => if i = ((j.2, j.1.2), j.1.1) then 1 else 0

/-- `S` is a sum of `r` products of an operator on the upper wire and an operator on the lower wire. -/
def SchmidtRankAtMost {α β : Type} (S : Matrix (α × β) (α × β) ℂ) (r : ℕ) : Prop :=
  ∃ (upper : Fin r → Matrix α α ℂ) (lower : Fin r → Matrix β β ℂ),
    ∀ i j, S i j = ∑ s, upper s i.1 j.1 * lower s i.2 j.2

/-- The value at `A` of an integer polynomial in the entries of a matrix. -/
def valueAt {ι : Type} (F : MvPolynomial (ι × ι) ℤ) (A : Matrix ι ι ℂ) : ℂ :=
  MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun p => A p.1 p.2) F

/-- On every line in the direction `E`, the function `f` is a polynomial of degree at most `m`. -/
def DegreeAlongAtMost {V : Type} [AddCommGroup V] [Module ℂ V] (f : V → ℂ) (E : V) (m : ℕ) : Prop :=
  ∀ A, ∃ q : Polynomial ℂ, q.natDegree ≤ m ∧ ∀ u : ℂ, f (A + u • E) = q.eval u

/-- The properties of the auxiliary polynomial of degree `N`. The two divisions round down. -/
structure IsAuxiliary (n k N : ℕ) (F : MvPolynomial (TwoWires n k × TwoWires n k) ℤ) : Prop where
  homogeneous : F.IsHomogeneous N
  at_swap : valueAt F (swapMatrix n k) ≠ 0
  bounded : ∀ A : Matrix (TwoWires n k) (TwoWires n k) ℂ, A.opNorm ≤ 1 → ‖valueAt F A‖ ≤ 64 ^ N
  /-- Thin from left to right: at most a fraction `2 ^ (-T)` of the full rank. -/
  along_low_rank : ∀ (E : Matrix (TwoWires n k) (TwoWires n k) ℂ) (T : ℕ), 0 < T →
    E.rank * 2 ^ T ≤ Fintype.card (TwoWires n k) → DegreeAlongAtMost (valueAt F) E (64 * N / T)
  /-- Thin from top to bottom. -/
  along_low_schmidt_rank : ∀ (S : Matrix (TwoWires n k) (TwoWires n k) ℂ) (r : ℕ), r ≤ (2 : ℝ) ^ √(n : ℝ) →
    SchmidtRankAtMost S r → DegreeAlongAtMost (valueAt F) S (N / 4)

/-- **The polynomial exists,** in every large degree. -/
def PolynomialExists : Prop :=
  ∀ n ≥ 4000, ∀ k, 2 ^ k ≤ n → ∀ᶠ N : ℕ in atTop, ∃ F, IsAuxiliary n k N F

end ThresholdCircuits
