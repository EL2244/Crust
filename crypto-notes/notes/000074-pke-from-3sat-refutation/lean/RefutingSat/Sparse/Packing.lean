import Shared.LinearAlgebra.Rank
import Shared.Complexity.Math.F2

/-!
# Packing blocks of low rank (Lemmas 11.15 and 11.16)

The rows and columns of blocks are indexed by the points of a grid, and the *grade* of a block is the squared distance
of its two points. Blocks of one grade whose points have the same sum share their inner coordinates. This creates cross
terms, but as in Behrend's construction a sphere contains no midpoints, so the cross terms all land in lower grades.
-/

noncomputable section
namespace RefutingSat.Sparse
open Complexity Finset Matrix

abbrev Point (D W : ℕ) : Type := Fin D → Fin W

variable {D W g r : ℕ} {B : Type} [Fintype B]

def grade (u u' : Point D W) : ℕ := ∑ i, (((u i).val : ℤ) - (u' i).val).natAbs ^ 2

def pointSum (u u' : Point D W) : Point D (2 * W) := fun i => ⟨u i + u' i, by omega⟩

theorem grade_le (u u' : Point D W) : grade u u' ≤ D * W ^ 2 :=
  (sum_le_card_nsmul _ _ (W ^ 2) fun i _ => Nat.pow_le_pow_left (by omega) 2).trans (by simp)

/-- Two different blocks with the same sum and grade interfere only in a lower grade. This is the parallelogram law. -/
theorem eq_of_le_grade {u u₁ u₂ u' : Point D W} (sums : pointSum u u₁ = pointSum u₂ u') (first : grade u u₁ = g)
    (second : grade u₂ u' = g) (le : g ≤ grade u u') : u₁ = u' ∧ u₂ = u := by
  have same (i) : (u i).val + u₁ i = u₂ i + u' i := congrArg Fin.val (congrFun sums i)
  have law : grade u u₁ + grade u₂ u' = 2 * grade u u' + 2 * grade u₁ u' := by
    simp only [grade, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => Int.natCast_inj.1 ?_
    have : ((u₂ i).val : ℤ) = (u i).val + (u₁ i).val - (u' i).val := by have := same i; omega
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq, this]
    push_cast
    ring
  have zero (i) : (u₁ i).val = u' i := by
    have := sum_eq_zero_iff.1 (show grade u₁ u' = 0 by omega) i (mem_univ i)
    have := (Nat.pow_eq_zero.1 this).1
    omega
  exact ⟨funext fun i => Fin.ext (zero i), funext fun i => Fin.ext (by have := same i; have := zero i; omega)⟩

/-- **Packing.** Up to changes in lower grades, the blocks of grade `g` form a matrix of low rank. -/
theorem exists_packing (E : Point D W → Point D W → Matrix B B F2) (low : ∀ u u', (E u u').rank ≤ r) (g : ℕ) :
    ∃ Z : Matrix (Point D W × B) (Point D W × B) F2, Z.rank ≤ (2 * W) ^ D * r ∧
      ∀ x y, g ≤ grade x.1 y.1 → Z x y = if grade x.1 y.1 = g then E x.1 y.1 x.2 y.2 else 0 := by
  classical
  choose L R factor using fun u u' => rank_le_iff_exists_mul.1 (low u u')
  let left : Matrix (Point D W × B) (Point D (2 * W) × Fin r) F2 := .of fun x c =>
    ∑ u₁, if pointSum x.1 u₁ = c.1 ∧ grade x.1 u₁ = g then L x.1 u₁ x.2 c.2 else 0
  let right : Matrix (Point D (2 * W) × Fin r) (Point D W × B) F2 := .of fun c y =>
    ∑ u₂, if pointSum u₂ y.1 = c.1 ∧ grade u₂ y.1 = g then R u₂ y.1 c.2 y.2 else 0
  refine ⟨left * right, ((rank_mul_le_left _ _).trans (rank_le_card_width _)).trans (by simp), ?_⟩
  rintro ⟨u, a⟩ ⟨u', b⟩ le
  have term (c) : left (u, a) c * right c (u', b) =
      if pointSum u u' = c.1 ∧ grade u u' = g then L u u' a c.2 * R u u' c.2 b else 0 := by
    simp only [left, right, of_apply]
    rw [sum_mul_sum, ← Fintype.sum_prod_type', Fintype.sum_eq_single (u', u)]
    · dsimp only; split_ifs <;> simp
    · rintro ⟨u₁, u₂⟩ other
      dsimp only
      by_cases first : pointSum u u₁ = c.1 ∧ grade u u₁ = g
      · have second : ¬(pointSum u₂ u' = c.1 ∧ grade u₂ u' = g) := fun second => by
          obtain ⟨rfl, rfl⟩ := eq_of_le_grade (first.1.trans second.1.symm) first.2 second.2 le
          exact other rfl
        rw [ite_eq_right second, mul_zero]
      · rw [ite_eq_right first, zero_mul]
  simp only [mul_apply, term, Fintype.sum_prod_type, factor]
  rw [sum_comm]
  by_cases h : grade u u' = g <;> simp [h]

/-- A matrix with few nonzero entries has low rank. -/
theorem rank_le_card_nonzero (E : Matrix B B F2) : E.rank ≤ #{p : B × B | E p.1 p.2 ≠ 0} := by
  classical
  refine (E.rank_le_card_of_support_subset _ fun a nonzero => ?_).trans (card_image_le (f := Prod.fst))
  simpa [Function.ne_iff] using nonzero

end RefutingSat.Sparse
