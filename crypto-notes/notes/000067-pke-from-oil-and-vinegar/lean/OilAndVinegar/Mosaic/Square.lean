import OilAndVinegar.Mosaic.Cells
import OilAndVinegar.Mosaic.Encoding
import OilAndVinegar.Mosaic.Tiles
import OilAndVinegar.Mosaic.Windows

/-!
# A random-looking square that is secretly close to a mosaic (Section 7.3)

Every cell of a square gets a key, and the keys of each grade pack their images of one matrix `X`. Only the kept rows
and columns are used. The square of windows is a mosaic. In each cell, the image is the window plus `A Γ + H B`, where
`A` and `B` (the paper's `F` and `G`) do not depend on `X`. The noise makes all these corrections at once, with one
product for each class. So the mosaic plus the noise is the square of images, with cross terms added.

The paper writes out factors of the interference. Here any factors with a small inner dimension will do.
-/

noncomputable section
namespace OilAndVinegar.Mosaic
open Finset Matrix

/-- The matrices that keys contribute to a window, for operators from side `s` to side `t`. -/
abbrev Contribution (F : Type) (M d s t : ℕ) : Type := Matrix (Fin t × Box M d) (Fin 6 × Fin s × Box M d) F

/-- The choices that the construction leaves open. The windows lie in a box of side `m + 1` and dimension `d`, the kept
rows have `z` extreme digits, the cells come from a box of side `Q` and dimension `D`, and operators go from side `s` to
side `t`. -/
structure Design (F : Type) [Field F] (m d z Q D s t : ℕ) where
  /-- The name of the key of each cell. -/
  name : Cell Q D → Word d
  far : ∀ j k, j ≠ k → Far (name j) (name k)
  /-- The numbering of the extreme digits of a row, and of its other digits. -/
  split : Places d z → Splitting d z
  split_isLeft : ∀ Z r, (split Z r).isLeft ↔ r ∈ Z.val
  /-- The left factor of a matrix of low rank. -/
  tall : Contribution F (m + 1) d s t → Matrix (Fin t × Box (m + 1) d) (Fin (interferenceRank (m + 1) d s t)) F
  /-- Its right factor. -/
  wide : Contribution F (m + 1) d s t → Matrix (Fin (interferenceRank (m + 1) d s t)) (Fin 6 × Fin s × Box (m + 1) d) F
  tall_mul_wide : ∀ N, N.rank ≤ interferenceRank (m + 1) d s t → tall N * wide N = N

/-- A key for each cell. -/
abbrev Keys (F : Type) (Q D s t : ℕ) : Type := Cell Q D → Operator F (Fin s) (Fin t)

/-- A position in a tile: a row of a block, and the digits of the block row that are not extreme. -/
abbrev Position (m d z t : ℕ) : Type := Fin t × Box m (d - z)

/-- A row or column of the grid: a row of cells, and the places of the extreme digits. -/
abbrev Grid (d z Q D : ℕ) : Type := Box Q D × Places d z

/-- A color: a grade, and the places and values of the extreme digits of the rows and of the columns. -/
abbrev Colors (d z Q D : ℕ) : Type := Grade Q D × (Places d z × Word z) × (Places d z × Word z)

variable {F : Type} [Field F] {m d z Q D s t : ℕ}

/-- The cells of one grade, the paper's `J_τ`. Their keys share a packed matrix. -/
def ofGrade (τ : Grade Q D) : Finset (Cell Q D) := {j | grade j = τ}

@[simp] theorem mem_ofGrade {τ : Grade Q D} {j : Cell Q D} : j ∈ ofGrade τ ↔ grade j = τ := by simp [ofGrade]

namespace Design
variable (design : Design F m d z Q D s t) (f : Keys F Q D s t) (X : Tiled F (Fin s) (Box (m + 1) d)) (j : Cell Q D)

/-! ## The square of windows is a mosaic -/

/-- The kept rows of the window of `j`, grouped into tiles. -/
def keptRow : Position m d z t × Places d z → Fin t × Box (m + 1) d
  | ((i, ξ), Z) => (i, kept (design.name j) (design.split Z) ξ)

theorem keptRow_injective : Function.Injective (design.keptRow j) := by
  rintro ⟨⟨i, ξ⟩, Z⟩ ⟨⟨i', ξ'⟩, Z'⟩ same
  obtain ⟨rfl, same_block⟩ := Prod.mk.inj same
  obtain ⟨rfl, rfl⟩ := eq_of_kept_eq design.split_isLeft same_block
  rfl

/-- The kept part of the image of a key, in the cell `j`. -/
def keptImage (key : Operator F (Fin s) (Fin t)) (X : Tiled F (Fin s) (Box (m + 1) d)) :
    Tiled F (Position m d z t) (Places d z) :=
  (insideTiles key X).submatrix (design.keptRow j) (design.keptRow j)

/-- The kept part of the window of `j`, on the packed matrix of its grade. -/
def keptWindow : Tiled F (Position m d z t) (Places d z) :=
  (window (design.name j) (packed design.name (ofGrade (grade j)) f X)).submatrix (design.keptRow j) (design.keptRow j)

/-- **The pattern.** The color of a tile says from which packed matrix it is cut, and from where. -/
def pattern : Grid d z Q D → Grid d z Q D → Colors d z Q D
  | (a, Z), (b, Z') =>
    (grade (a, b), (Z, bitsAt (design.split Z) (design.name (a, b))),
      (Z', bitsAt (design.split Z') (design.name (a, b))))

/-- The tiles into which the packed matrices are cut. -/
def tiles : Colors d z Q D → Matrix (Position m d z t) (Position m d z t) F
  | (τ, (Z, bits), (Z', bits')) =>
    (packed design.name (ofGrade τ) f X).submatrix (Prod.map id (point (design.split Z) bits))
      (Prod.map id (point (design.split Z') bits'))

theorem ofCells_keptWindow : ofCells (design.keptWindow f X) = mosaic design.pattern (design.tiles f X) := by
  ext ⟨⟨i, ξ⟩, a, Z⟩ ⟨⟨i', ξ'⟩, b, Z'⟩
  simp [ofCells, keptWindow, keptRow, window, pattern, tiles, shift_kept]

/-! ## The difference between an image and its window -/

/-- What the other keys of its grade contribute to the window of `j`. -/
def interference (factors : Cell Q D → Fin 6 → Matrix (Fin t) (Fin s) F) : Contribution F (m + 1) d s t :=
  contribution design.name (m + 1) j ((ofGrade (grade j)).erase j) factors

theorem tall_mul_wide_interference (factors : Cell Q D → Fin 6 → Matrix (Fin t) (Fin s) F) :
    design.tall (design.interference j factors) * design.wide (design.interference j factors) =
      design.interference j factors :=
  design.tall_mul_wide _ <| by
    simpa only [interference, Fintype.card_fin] using rank_contribution_le (M := m + 1) design.name
      (fun k (other : k ∈ (ofGrade (grade j)).erase j) => design.far j k (ne_of_mem_erase other).symm) factors

/-- The space of columns in which the interference from the left lies. -/
def A : Matrix (Position m d z t × Places d z) (Fin (interferenceRank (m + 1) d s t)) F :=
  (design.tall (design.interference j (lefts f))).submatrix (design.keptRow j) id

/-- The space of rows in which the interference from the right lies. -/
def B : Matrix (Fin (interferenceRank (m + 1) d s t)) (Position m d z t × Places d z) F :=
  (design.tall (design.interference j (rights f)))ᵀ.submatrix id (design.keptRow j)

/-- The product `A Γ` cancels the interference from the left. -/
def Γ : Matrix (Fin (interferenceRank (m + 1) d s t)) (Position m d z t × Places d z) F :=
  (-(design.wide (design.interference j (lefts f)) * sixCopies X *
    (contribution design.name (m + 1) j (ofGrade (grade j)) (rights f))ᵀ)).submatrix id (design.keptRow j)

/-- The product `H B` cancels the interference from the right. -/
def H : Matrix (Position m d z t × Places d z) (Fin (interferenceRank (m + 1) d s t)) F :=
  (-(contribution design.name (m + 1) j {j} (lefts f) * sixCopies X *
    (design.wide (design.interference j (rights f)))ᵀ)).submatrix (design.keptRow j) id

/-- **In each cell, the image is the window plus `A Γ + H B`.** -/
theorem keptImage_eq : design.keptImage j (f j) X =
    design.keptWindow f X j + (design.A f j * design.Γ f X j + design.H f X j * design.B f j) := by
  have left := design.tall_mul_wide_interference j (lefts f)
  have right := congrArg transpose (design.tall_mul_wide_interference j (rights f))
  rw [transpose_mul] at right
  -- The rows and columns may be discarded after multiplying.
  rw [A, Γ, H, B, ← submatrix_mul _ _ _ id _ Function.bijective_id, ← submatrix_mul _ _ _ id _ Function.bijective_id]
  -- In each product, the two factors of an interference come together again.
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, left]
  rw [Matrix.neg_mul, Matrix.mul_assoc _ (design.wide _)ᵀ, right]
  -- What is left is the identity for the whole window.
  rw [keptImage, image_eq_window_sub design.name f X (mem_ofGrade.2 rfl), sub_sub, sub_eq_add_neg, neg_add]
  rfl

/-! ## The noise -/

/-- **The noise.** It adds `A Γ + H B` to every cell, and the cells of each class share their rank. -/
def noise : Tiled F (Position m d z t) (Grid d z Q D) :=
  leftOfClasses (design.A f) * rightOfClasses (design.Γ f X) +
    leftOfClasses (design.H f X) * rightOfClasses (design.B f)

/-- The cross terms that the noise puts in the cell `j`. -/
def cross : Tiled F (Position m d z t) (Places d z) :=
  crossTerms (design.A f) (design.Γ f X) j + crossTerms (design.H f X) (design.B f) j

/-- The square of images, with the cross terms added. -/
def square : Tiled F (Position m d z t) (Grid d z Q D) :=
  ofCells fun j => design.keptImage j (f j) X + design.cross f X j

/-- **The square is a mosaic plus the noise.** -/
theorem square_eq : design.square f X = mosaic design.pattern (design.tiles f X) + design.noise f X := by
  simp only [square, noise, ← ofCells_keptWindow, leftOfClasses_mul_rightOfClasses, ← ofCells_add, keptImage_eq, cross]
  congr 1
  funext j
  abel

/-- **The noise has low rank,** and for fixed keys it lies in the same two spaces for every `X`. -/
theorem sharedSpaces_noise {L : Type} (X : L → Tiled F (Fin s) (Box (m + 1) d)) {r : ℝ}
    (le : (Fintype.card (Class Q D) * interferenceRank (m + 1) d s t : ℝ) ≤ r) :
    SharedSpaces (fun l => design.noise f (X l)) r :=
  ⟨_, inferInstance, leftOfClasses (design.A f), rightOfClasses (design.B f),
    by rwa [Fintype.card_prod (Class Q D), Fintype.card_fin, Nat.cast_mul], fun _ => ⟨_, _, rfl⟩⟩

/-- The four factors of a cell depend only on the keys of its grade, because each grade has its own packed matrix. -/
theorem factors_congr {f f' : Keys F Q D s t} (same : ∀ k ∈ ofGrade (grade j), f k = f' k) :
    design.A f j = design.A f' j ∧ design.Γ f X j = design.Γ f' X j ∧
      design.H f X j = design.H f' X j ∧ design.B f j = design.B f' j := by
  have left {keys : Finset (Cell Q D)} (subset : keys ⊆ ofGrade (grade j)) :
      contribution design.name (m + 1) j keys (lefts f) = contribution design.name (m + 1) j keys (lefts f') :=
    contribution_congr _ _ fun k mem => by unfold lefts; rw [same k (subset mem)]
  have right {keys : Finset (Cell Q D)} (subset : keys ⊆ ofGrade (grade j)) :
      contribution design.name (m + 1) j keys (rights f) = contribution design.name (m + 1) j keys (rights f') :=
    contribution_congr _ _ fun k mem => by unfold rights; rw [same k (subset mem)]
  have own : {j} ⊆ ofGrade (grade j) := singleton_subset_iff.2 (mem_ofGrade.2 rfl)
  have others := erase_subset j (ofGrade (grade j))
  simp only [A, Γ, H, B, interference, left own, left others, right others, right subset_rfl, and_self]

/-- **The cross terms in a cell depend only on the keys of higher grade.** -/
theorem cross_congr {f f' : Keys F Q D s t} (same : ∀ k, grade j < grade k → f k = f' k) :
    design.cross f X j = design.cross f' X j := by
  have factors (k : Cell Q D) (higher : grade j < grade k) :=
    design.factors_congr X k (f := f) (f' := f') fun i mem => same i (higher.trans_eq (mem_ofGrade.1 mem).symm)
  choose same_A same_Γ same_H same_B using factors
  rw [cross, cross, crossTerms_congr same_A same_Γ, crossTerms_congr same_H same_B]

end Design
end OilAndVinegar.Mosaic
