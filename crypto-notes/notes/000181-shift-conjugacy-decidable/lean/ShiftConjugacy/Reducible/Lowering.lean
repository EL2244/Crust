import ShiftConjugacy.Reducible.Triangular
import Shared.LinearAlgebra.Blocks
/-!
# Adding graphs without cycles to a step

If H and H' have no cycles and HR = RH', then under a condition on heights, R is a product of steps from H + RS to
H' + SR. The vertices are exchanged for their images one height at a time, from the bottom up. This one lemma gives both
facts about towers that Proposition 13.1 needs, and takes the place of the paper's argument with rays.
-/
namespace ShiftConjugacy.Components
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {g : ι → ℕ} {H : Matrix ι ι ℤ}

/-- Every edge of `H` lowers the height `g`. -/
structure Lowers (g : ι → ℕ) (H : Matrix ι ι ℤ) : Prop where
  nonneg : Nonneg H
  lt : ∀ i j, H i j ≠ 0 → g j < g i

/-- The projection on the vertices of positive height. -/
def aboveBottom (g : ι → ℕ) : Matrix ι ι ℤ := diagonal fun i => if g i = 0 then 0 else 1

omit [Fintype ι] in
theorem aboveBottom_nonneg : Nonneg (aboveBottom g) ∧ Nonneg (1 - aboveBottom g) := by
  constructor <;> intro i j <;> simp only [aboveBottom, Matrix.sub_apply, Matrix.one_apply, diagonal_apply] <;>
    split_ifs <;> simp

theorem Lowers.aboveBottom_mul (h : Lowers g H) : aboveBottom g * H = H := by
  ext i j
  have := h.lt i j
  rw [aboveBottom, diagonal_mul]
  split_ifs <;> omega

theorem Lowers.mul_aboveBottom (h : Lowers g H) : Lowers (g · - 1) (H * aboveBottom g) := by
  refine ⟨h.nonneg.mul aboveBottom_nonneg.1, fun i j => ?_⟩
  have := h.lt i j
  rw [aboveBottom, mul_diagonal]
  split_ifs <;> omega

variable {g' : κ → ℕ} {H' : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} {S : Matrix κ ι ℤ}

/-- `R` keeps the height, and intertwines two graphs that lower it. -/
structure KeepsHeight (g : ι → ℕ) (g' : κ → ℕ) (H : Matrix ι ι ℤ) (H' : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) : Prop where
  source : Lowers g H
  target : Lowers g' H'
  nonneg : Nonneg R
  level : ∀ i j, R i j ≠ 0 → g i = g' j
  HR : H * R = R * H'

namespace KeepsHeight
variable (h : KeepsHeight g g' H H' R)
include h

theorem aboveBottom_comm : aboveBottom g * R = R * aboveBottom g' := by
  ext i j
  have := h.level i j
  rw [aboveBottom, aboveBottom, diagonal_mul, mul_diagonal]
  split_ifs <;> omega

/-- The first step exchanges the vertices of height 0. It leads to a graph on the vertices of both sides, which again
has the form H₁ + R₁S₁. -/
theorem first_step (hS : Nonneg S) : PositiveSteps (H + R * S)
    (fromBlocks (H * aboveBottom g) 0 0 0 + fromRows R (1 - aboveBottom g') * fromCols (S * aboveBottom g) (H' + S * R))
    (fromCols (aboveBottom g) R) := by
  refine .step (fromRows (H + R * S) ((1 - aboveBottom g') * S)) ?_ ?_ ?_ ?_
  · rintro i (j | j); exacts [aboveBottom_nonneg.1 i j, h.nonneg i j]
  · rintro (i | i); exacts [h.source.nonneg.add (h.nonneg.mul hS) i, aboveBottom_nonneg.2.mul hS i]
  · simp only [fromCols_mul_fromRows, Matrix.mul_add, h.source.aboveBottom_mul, ← Matrix.mul_assoc, h.aboveBottom_comm,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  · simp only [fromRows_mul_fromCols, fromBlocks_add, zero_add, fromBlocks_inj]
    refine ⟨by rw [Matrix.add_mul, Matrix.mul_assoc], by rw [Matrix.add_mul, Matrix.mul_add, h.HR, Matrix.mul_assoc],
      Matrix.mul_assoc .., ?_⟩
    rw [Matrix.mul_add, Matrix.sub_mul _ _ H', h.target.aboveBottom_mul, Matrix.one_mul, sub_self, zero_add,
      Matrix.mul_assoc]

/-- H₁ and R₁ satisfy the same hypothesis, with all heights smaller by one. -/
theorem descend : KeepsHeight (Sum.elim (g · - 1) fun _ : κ => 0) (g' · - 1) (fromBlocks (H * aboveBottom g) 0 0 0)
    (H' * aboveBottom g') (fromRows R (1 - aboveBottom g')) where
  source := ⟨nonneg_fromBlocks.2 ⟨h.source.mul_aboveBottom.nonneg, .zero, .zero, .zero⟩, by
    rintro (i | i) (j | j) <;> first | exact h.source.mul_aboveBottom.lt i j | exact fun e => (e rfl).elim⟩
  target := h.target.mul_aboveBottom
  nonneg := by rintro (i | i); exacts [h.nonneg i, aboveBottom_nonneg.2 i]
  level := by
    rintro (i | i) j edge
    · exact congrArg (· - 1) (h.level i j edge)
    · change (1 - aboveBottom g') i j ≠ 0 at edge
      change 0 = g' j - 1
      simp only [aboveBottom, Matrix.sub_apply, Matrix.one_apply, diagonal_apply] at edge
      split_ifs at edge <;> simp_all
  HR := by
    simp only [fromBlocks_mul_fromRows, fromRows_mul, Matrix.zero_mul, add_zero]
    rw [Matrix.mul_assoc, h.aboveBottom_comm, ← Matrix.mul_assoc, h.HR, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - _),
      Matrix.sub_mul, h.target.aboveBottom_mul, Matrix.one_mul, sub_self, Matrix.zero_mul]

/-- **R is a product of steps from H + RS to H' + SR**, one for each height. -/
theorem steps (hS : Nonneg S) (n : ℕ) (hg : ∀ i, g i ≤ n) (hg' : ∀ j, g' j ≤ n) :
    PositiveSteps (H + R * S) (H' + S * R) R := by
  induction n generalizing ι g' H' with
  | zero =>
    obtain rfl : H = 0 := by ext i j; have := h.source.lt i j; have := hg i; change _ = (0 : ℤ); omega
    obtain rfl : H' = 0 := by ext i j; have := h.target.lt i j; have := hg' i; change _ = (0 : ℤ); omega
    exact .step S h.nonneg hS (zero_add _).symm (zero_add _).symm
  | succ n ih =>
    have rest := ih (S := fromCols (S * aboveBottom g) (H' + S * R)) h.descend
      (by rintro i (j | j); exacts [hS.mul aboveBottom_nonneg.1 i j, h.target.nonneg.add (hS.mul h.nonneg) i j])
      (by rintro (i | j); exacts [Nat.sub_le_of_le_add (hg i), Nat.zero_le _]) fun j => Nat.sub_le_of_le_add (hg' j)
    have product : fromCols (aboveBottom g) R * fromRows R (1 - aboveBottom g') = R := by
      rw [fromCols_mul_fromRows, h.aboveBottom_comm, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    have same_end : H' * aboveBottom g' + fromCols (S * aboveBottom g) (H' + S * R) * fromRows R (1 - aboveBottom g') =
        H' + S * R := by
      simp only [fromCols_mul_fromRows, Matrix.mul_assoc, h.aboveBottom_comm, Matrix.mul_sub, Matrix.add_mul,
        Matrix.mul_one]
      abel
    have := Steps.trans (h.first_step hS) rest
    rwa [same_end, product] at this

end KeepsHeight
end ShiftConjugacy.Components
