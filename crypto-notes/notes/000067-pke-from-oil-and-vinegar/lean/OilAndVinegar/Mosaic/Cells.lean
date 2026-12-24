import OilAndVinegar.Definitions.Construction
import OilAndVinegar.Mosaic.Heights

/-!
# Sharing rank between cells (Sections 3.2 and 7.3)

A square of cells is to be corrected by a product `A j * B j` of low rank in each cell `j`. All the cells of one *class*
are corrected by a single product of that rank, at the price of cross terms in other cells. Behrend's observation, that
a sphere contains no midpoints, gives few classes and an order on the cells in which cross terms always land on earlier
ones.
-/

noncomputable section
namespace OilAndVinegar.Mosaic
open Finset Matrix

/-! ## Grades and classes -/

/-- A cell `(a, b)` of the square. Its row and its column are points of a box. -/
abbrev Cell (Q D : ℕ) : Type := Box Q D × Box Q D

/-- The possible grades of a cell. -/
abbrev Grade (Q D : ℕ) : Type := Fin (D * Q ^ 2 + 1)

/-- A class of cells is given by a grade and a value of `a + b`. -/
abbrev Class (Q D : ℕ) : Type := Grade Q D × Box (2 * Q) D

variable {Q D : ℕ}

/-- The squared Euclidean distance. -/
def sqDist (a b : Box Q D) : ℕ := ∑ r, ((a r).val - (b r).val : ℤ).natAbs ^ 2

theorem sqDist_le (a b : Box Q D) : sqDist a b ≤ D * Q ^ 2 :=
  (sum_le_card_nsmul _ _ (Q ^ 2) fun r _ => Nat.pow_le_pow_left (by omega) 2).trans (by simp)

theorem eq_of_sqDist_eq_zero {a b : Box Q D} (zero : sqDist a b = 0) : a = b := by
  ext r
  have := (Nat.pow_eq_zero.1 (sum_eq_zero_iff.1 zero r (mem_univ r))).1
  omega

/-- The grade `|a - b|²` of the cell `(a, b)`. -/
def grade (j : Cell Q D) : Grade Q D := ⟨sqDist j.1 j.2, Nat.lt_succ_of_le (sqDist_le ..)⟩

/-- The class of a cell. -/
def classOf (j : Cell Q D) : Class Q D := (grade j, fun r => ⟨(j.1 r).val + (j.2 r).val, by omega⟩)

/-- **A sphere contains no midpoints.** If `(a, b')` and `(a', b)` are different cells of one class, then their cross
term lands on a cell `(a, b)` of smaller grade. -/
theorem grade_lt_of_classOf_eq {a b a' b' : Box Q D} (same : classOf (a, b') = classOf (a', b))
    (ne : (a', b') ≠ (a, b)) : grade (a, b) < grade (a, b') := by
  have same_grade : sqDist a b' = sqDist a' b := congrArg (fun c : Class Q D => c.1.val) same
  have same_sum (r) : (a r).val + (b' r).val = (a' r).val + (b r).val :=
    congrArg (fun c : Class Q D => (c.2 r).val) same
  have parallelogram : sqDist a b' + sqDist a' b = 2 * sqDist a b + 2 * sqDist a' a := by
    simp only [sqDist, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => Int.natCast_inj.1 ?_
    push_cast [Int.natCast_natAbs, sq_abs]
    rw [show ((b' r).val : ℤ) = (a' r).val + (b r).val - (a r).val by have := same_sum r; omega]
    ring
  have apart : sqDist a' a ≠ 0 := fun zero => by
    obtain rfl := eq_of_sqDist_eq_zero zero
    exact ne (Prod.ext rfl (funext fun r => Fin.ext (Nat.add_left_cancel (same_sum r))))
  change sqDist a b < sqDist a b'
  omega

/-! ## One product for each class -/

variable {F R I P G : Type} [Field F]

/-- The square whose cell `j` holds the grid of tiles `X j`. -/
def ofCells (X : Cell Q D → Tiled F P G) : Tiled F P (Box Q D × G) :=
  of fun (p, a, g) (p', b, g') => X (a, b) (p, g) (p', g')

theorem ofCells_add (X Y : Cell Q D → Tiled F P G) : ofCells (fun j => X j + Y j) = ofCells X + ofCells Y := rfl

/-- For each class, the left factors of its cells, each in the row of its cell. -/
def leftOfClasses (A : Cell Q D → Matrix (P × G) I F) : Matrix (P × Box Q D × G) (Class Q D × I) F :=
  of fun (p, a, g) (c, i) => ∑ b, if classOf (a, b) = c then A (a, b) (p, g) i else 0

/-- For each class, the right factors of its cells, each in the column of its cell. -/
def rightOfClasses (B : Cell Q D → Matrix I (P × G) F) : Matrix (Class Q D × I) (P × Box Q D × G) F :=
  of fun (c, i) (p, b, g) => ∑ a, if classOf (a, b) = c then B (a, b) i (p, g) else 0

variable [Fintype I]

/-- The cross terms that land on the cell `j`. Each comes from a cell in its row and one of the same class in its
column. -/
def crossTerms (A : Cell Q D → Matrix R I F) (B : Cell Q D → Matrix I R F) (j : Cell Q D) : Matrix R R F :=
  ∑ k ∈ univ.erase j, if classOf (j.1, k.2) = classOf (k.1, j.2) then A (j.1, k.2) * B (k.1, j.2) else 0

/-- **One product corrects all the cells,** up to cross terms. -/
theorem leftOfClasses_mul_rightOfClasses (A : Cell Q D → Matrix (P × G) I F) (B : Cell Q D → Matrix I (P × G) F) :
    leftOfClasses A * rightOfClasses B = ofCells fun j => A j * B j + crossTerms A B j := by
  have all_pairs (j : Cell Q D) : A j * B j + crossTerms A B j =
      ∑ k : Cell Q D, if classOf (j.1, k.2) = classOf (k.1, j.2) then A (j.1, k.2) * B (k.1, j.2) else 0 := by
    rw [crossTerms, ← add_sum_erase _ _ (mem_univ j), ite_eq_left rfl]
  ext ⟨p, a, g⟩ ⟨p', b, g'⟩
  calc (leftOfClasses A * rightOfClasses B) (p, a, g) (p', b, g')
    _ = ∑ k : Cell Q D, ∑ x : Class Q D × I, (if classOf (a, k.2) = x.1 then A (a, k.2) (p, g) x.2 else 0) *
          if classOf (k.1, b) = x.1 then B (k.1, b) x.2 (p', g') else 0 := by
      rw [Matrix.mul_apply, sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp only [leftOfClasses, rightOfClasses, of_apply, sum_mul_sum, Fintype.sum_prod_type_right]
    _ = _ := by
      -- A left and a right factor meet only if their cells have the same class.
      simp only [all_pairs, ofCells, of_apply, Matrix.sum_apply]
      refine sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type_right]
      split_ifs with same <;> simp [same, Matrix.mul_apply]

/-- **Cross terms come from cells of higher grade.** -/
theorem crossTerms_congr {A A' : Cell Q D → Matrix R I F} {B B' : Cell Q D → Matrix I R F} {j : Cell Q D}
    (left : ∀ k, grade j < grade k → A k = A' k) (right : ∀ k, grade j < grade k → B k = B' k) :
    crossTerms A B j = crossTerms A' B' j := by
  refine sum_congr rfl fun k other => ite_congr rfl (fun same => ?_) fun _ => rfl
  have higher : grade j < grade (j.1, k.2) := grade_lt_of_classOf_eq same (ne_of_mem_erase other)
  rw [left _ higher, right _ (higher.trans_eq (congrArg Prod.fst same))]

end OilAndVinegar.Mosaic
