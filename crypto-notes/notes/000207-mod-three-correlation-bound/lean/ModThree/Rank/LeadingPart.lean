import Shared.LinearAlgebra.RankBlocks

/-!
# The leading part of a matrix (Lemma 2.1)

Every basis vector `j` has an integer degree `deg j`. The entry `A i j` of a matrix goes from `j` to `i`.
-/

noncomputable section

namespace ModThree

open Finset Matrix Kronecker

variable {I J K : Type} [Field K] {deg : I → ℤ} {deg' : J → ℤ} {A B : Matrix I I K} {C : Matrix J J K} {D E : ℤ}

/-- `A` raises degrees by at most `D`. -/
def Raises (deg : I → ℤ) (A : Matrix I I K) (D : ℤ) : Prop := ∀ i j, deg j + D < deg i → A i j = 0

/-- The leading part keeps the entries that raise the degree by exactly `D`. -/
def leadingPart (deg : I → ℤ) (A : Matrix I I K) (D : ℤ) : Matrix I I K :=
  of fun i j => if deg i = deg j + D then A i j else 0

/-- The block of the leading part that goes from degree `t` to degree `t + D`. -/
def leadingBlock (deg : I → ℤ) (A : Matrix I I K) (D t : ℤ) : Matrix I I K :=
  of fun i j => if deg i = t + D ∧ deg j = t then A i j else 0

/-! ## The staircase -/

section
variable [Fintype I] [DecidableEq I]

/-- The matrix is zero below its leading blocks, so its rank is at least the sum of theirs. -/
theorem Raises.sum_rank_leadingBlock_le (hA : Raises deg A D) (s : Finset ℤ) :
    ∑ t ∈ s, (leadingBlock deg A D t).rank ≤ A.rank := by
  let keep (s : Finset ℤ) : Matrix I I K := diagonal fun j => if deg j ∈ s then 1 else 0
  refine le_trans ?_ (rank_mul_le_left A (keep s))
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert t s below ih =>
    -- The rows of degree `t + D` vanish on the columns of lower degree than `t`. Apply Frobenius's inequality.
    have frobenius := rank_mul_add_rank_mul_le (keep {t + D}) (A * keep (insert t s)) (keep s)
    have rows : keep {t + D} * (A * keep (insert t s)) = leadingBlock deg A D t := by
      ext i j
      have := hA i j
      have := below (deg j)
      simp [keep, leadingBlock]
      grind
    have columns : A * keep (insert t s) * keep s = A * keep s := by
      ext i j
      by_cases h : deg j ∈ s <;> simp [keep, h]
    have corner : leadingBlock deg A D t * keep s = 0 := by
      ext i j
      have := below (deg j)
      simp [keep, leadingBlock]
      grind
    rw [rows, columns, corner, Matrix.rank_zero] at frobenius
    rw [sum_insert fun h => (below t h).false]
    omega

/-- **Lemma 2.1.** A map that raises degrees by at most `D` has rank at least that of its leading part. -/
theorem Raises.rank_leadingPart_le (hA : Raises deg A D) : (leadingPart deg A D).rank ≤ A.rank := by
  have blocks : leadingPart deg A D = ∑ t ∈ univ.image deg, leadingBlock deg A D t := by
    ext i j
    rw [Matrix.sum_apply, sum_eq_single (deg j) (fun t _ ne => by simp [leadingBlock, ne.symm]) (by simp)]
    simp [leadingPart, leadingBlock]
  rw [blocks]
  exact (Matrix.rank_sum_le _ _).trans (hA.sum_rank_leadingBlock_le _)

end

/-! ## Rules for degrees and leading parts -/

namespace Raises

theorem mono (hA : Raises deg A D) (h : D ≤ E) : Raises deg A E := fun i j _ => hA i j (by omega)
theorem congr (hA : Raises deg A D) (h : A = B) : Raises deg B D := h ▸ hA
theorem zero : Raises deg (0 : Matrix I I K) D := fun _ _ _ => rfl
theorem add (hA : Raises deg A D) (hB : Raises deg B D) : Raises deg (A + B) D := fun i j h => by
  simp [hA i j h, hB i j h]
theorem sub (hA : Raises deg A D) (hB : Raises deg B D) : Raises deg (A - B) D := fun i j h => by
  simp [hA i j h, hB i j h]
theorem smul (hA : Raises deg A D) (c : K) : Raises deg (c • A) D := fun i j h => by simp [hA i j h]
theorem diagonal [DecidableEq I] (s : I → K) : Raises deg (diagonal s) 0 := fun _ _ h =>
  diagonal_apply_ne _ (by rintro rfl; omega)
theorem one [DecidableEq I] : Raises deg (1 : Matrix I I K) 0 := diagonal _

theorem mul [Fintype I] (hA : Raises deg A D) (hB : Raises deg B E) : Raises deg (A * B) (D + E) := fun i j _ =>
  Matrix.mul_apply.trans <| sum_eq_zero fun k _ => by have := hA i k; have := hB k j; grind

theorem leadingPart_eq_zero (hA : Raises deg A D) (h : D < E) : leadingPart deg A E = 0 :=
  Matrix.ext fun i j => ite_eq_right_iff.2 fun _ => hA i j (by omega)

theorem leadingPart_mul [Fintype I] (hA : Raises deg A D) (hB : Raises deg B E) :
    leadingPart deg (A * B) (D + E) = leadingPart deg A D * leadingPart deg B E := by
  ext i j
  simp only [leadingPart, of_apply, Matrix.mul_apply]
  split_ifs
  · exact sum_congr rfl fun k _ => by have := hA i k; have := hB k j; grind
  · exact (sum_eq_zero fun k _ => by grind).symm

end Raises

theorem raises_leadingPart : Raises deg (leadingPart deg A D) D := fun _ _ h => ite_eq_right h.ne'

theorem leadingBlock_leadingPart (t : ℤ) : leadingBlock deg (leadingPart deg A D) D t = leadingBlock deg A D t := by
  ext i j
  simp only [leadingBlock, leadingPart, of_apply]
  grind

theorem leadingPart_add : leadingPart deg (A + B) D = leadingPart deg A D + leadingPart deg B D := by
  ext i j
  by_cases h : deg i = deg j + D <;> simp [leadingPart, h]

theorem leadingPart_smul (c : K) : leadingPart deg (c • A) D = c • leadingPart deg A D := by
  ext i j
  simp [leadingPart]

theorem leadingPart_diagonal [DecidableEq I] (s : I → K) : leadingPart deg (diagonal s) 0 = diagonal s := by
  ext i j
  by_cases h : i = j <;> simp [leadingPart, h]

theorem leadingPart_one [DecidableEq I] : leadingPart deg (1 : Matrix I I K) 0 = 1 := leadingPart_diagonal _

/-- **The unknown drops out.** Whatever is added to `A`, as long as it raises degrees by less, the rank stays at least
that of the leading part of `A`. -/
theorem Raises.rank_leadingPart_le_add [Fintype I] [DecidableEq I] (hA : Raises deg A D) (hB : Raises deg B E)
    (less : E < D) : (leadingPart deg A D).rank ≤ (A + B).rank := by
  simpa [leadingPart_add, hB.leadingPart_eq_zero less] using (hA.add (hB.mono less.le)).rank_leadingPart_le

/-! ## Products of basis vectors -/

/-- The degree of a product of two basis vectors is the sum of their degrees. -/
def sumDeg (deg : I → ℤ) (deg' : J → ℤ) (i : I × J) : ℤ := deg i.1 + deg' i.2

theorem Raises.kronecker {F : ℤ} (hA : Raises deg A D) (hC : Raises deg' C E) (h : D + E = F := by omega) :
    Raises (sumDeg deg deg') (A ⊗ₖ C) F := fun i j => by
  have := hA i.1 j.1
  have := hC i.2 j.2
  simp only [sumDeg, kroneckerMap_apply]
  grind

theorem Raises.leadingPart_kronecker {F : ℤ} (hA : Raises deg A D) (hC : Raises deg' C E) (h : D + E = F) :
    leadingPart (sumDeg deg deg') (A ⊗ₖ C) F = leadingPart deg A D ⊗ₖ leadingPart deg' C E := by
  ext i j
  have := hA i.1 j.1
  have := hC i.2 j.2
  simp only [leadingPart, kroneckerMap_apply, of_apply]
  grind [sumDeg]

end ModThree
