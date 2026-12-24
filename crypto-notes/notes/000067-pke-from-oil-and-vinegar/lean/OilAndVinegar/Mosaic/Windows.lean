import OilAndVinegar.Mosaic.Heights
import OilAndVinegar.Operators.Tiles

/-!
# Many random-looking matrices are windows on one (Sections 3.1 and 7.2)

A large matrix `X` is cut into blocks, whose rows and columns are the points of a box. The *image* of a key is the
result of applying it to every block, `insideTiles (f j) X`. Shifting the work of each key by its name and adding up
packs all the images into one matrix `W`, which is much smaller than the images combined. The *window* of a key on `W`
shows its image, mixed with interference from the other keys. The heights show that the interference has low rank.
-/

noncomputable section
namespace OilAndVinegar.Mosaic
open Finset Matrix Kronecker

variable {F J S T : Type} [Field F] {M d : ℕ} (name : J → Word d)

/-- The left factors `A_{j,i}` of the keys. -/
def lefts (f : J → Operator F S T) : J → Fin 6 → Matrix T S F := fun j i => (f j i).1

/-- The right factors `B_{j,i}`, transposed so that columns can be treated like rows. -/
def rights (f : J → Operator F S T) : J → Fin 6 → Matrix T S F := fun j i => (f j i).2ᵀ

/-- One copy of `X` for each of the six products, along the diagonal. -/
def sixCopies {R : Type} (X : Matrix R R F) : Matrix (Fin 6 × R) (Fin 6 × R) F := (1 : Matrix (Fin 6) (Fin 6) F) ⊗ₖ X

/-- The matrix that sends the block rows `X_u` to `W_x = ∑ j, A_j X_{x - j}`, for the six products side by side. -/
def spread (M : ℕ) (keys : Finset J) (A : J → Fin 6 → Matrix T S F) :
    Matrix (T × Box (M + 1) d) (Fin 6 × S × Box M d) F :=
  of fun (t, x) (i, s, u) => ∑ j ∈ keys, if shift (name j) u = x then A j i t s else 0

/-- The matrix `W` into which the given keys pack their images. -/
def packed [Fintype S] (keys : Finset J) (f : J → Operator F S T) (X : Tiled F S (Box M d)) :
    Tiled F T (Box (M + 1) d) :=
  spread name M keys (lefts f) * sixCopies X * (spread name M keys (rights f))ᵀ

/-- The window of the key named `w`: the block rows and columns `u + w`. -/
def window (w : Word d) (W : Tiled F T (Box (M + 1) d)) : Tiled F T (Box M d) :=
  W.submatrix (Prod.map id (shift w)) (Prod.map id (shift w))

/-- What the given keys contribute to the window of `j`: the rows of `spread` that lie in that window. -/
def contribution (M : ℕ) (j : J) (keys : Finset J) (A : J → Fin 6 → Matrix T S F) :
    Matrix (T × Box M d) (Fin 6 × S × Box M d) F :=
  of fun (t, v) (i, s, u) => ∑ k ∈ keys, if shift (name k) u = shift (name j) v then A k i t s else 0

theorem contribution_congr (j : J) {keys : Finset J} {A A' : J → Fin 6 → Matrix T S F} (same : ∀ k ∈ keys, A k = A' k) :
    contribution name M j keys A = contribution name M j keys A' := by
  ext ⟨t, v⟩ ⟨i, s, u⟩
  exact sum_congr rfl fun k mem => by rw [same k mem]

/-! ## A window is an image plus interference -/

theorem contribution_eq_own_add_others [DecidableEq J] {j : J} {keys : Finset J} (mem : j ∈ keys)
    (A : J → Fin 6 → Matrix T S F) :
    contribution name M j keys A = contribution name M j {j} A + contribution name M j (keys.erase j) A := by
  ext ⟨t, v⟩ ⟨i, s, u⟩
  simp only [contribution, of_apply, Matrix.add_apply, sum_singleton, ← add_sum_erase keys _ mem]

variable [Fintype S] (f : J → Operator F S T) (X : Tiled F S (Box M d))

theorem window_packed (j : J) (keys : Finset J) :
    window (name j) (packed name keys f X) =
      contribution name M j keys (lefts f) * sixCopies X * (contribution name M j keys (rights f))ᵀ := by
  ext ⟨t, v⟩ ⟨t', v'⟩
  simp only [window, packed, submatrix_apply, Matrix.mul_apply, transpose_apply, spread, contribution, of_apply,
    Prod.map_apply, id]

/-- A key's own contribution to its window is its image. -/
theorem own_contribution (j : J) :
    contribution name M j {j} (lefts f) * sixCopies X * (contribution name M j {j} (rights f))ᵀ =
      insideTiles (f j) X := by
  ext ⟨t, v⟩ ⟨t', v'⟩
  simp [contribution, sixCopies, lefts, rights, insideTiles, Operator.apply, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply]

/-- **The image is the window, up to interference.** Each of the two terms of the interference has the contribution of
the other keys as a factor, and that factor does not depend on `X`. -/
theorem image_eq_window_sub [DecidableEq J] {j : J} {keys : Finset J} (mem : j ∈ keys) :
    insideTiles (f j) X = window (name j) (packed name keys f X)
      - contribution name M j (keys.erase j) (lefts f) * sixCopies X * (contribution name M j keys (rights f))ᵀ
      - contribution name M j {j} (lefts f) * sixCopies X * (contribution name M j (keys.erase j) (rights f))ᵀ := by
  rw [window_packed, ← own_contribution name]
  simp only [contribution_eq_own_add_others name mem, transpose_add, Matrix.add_mul, Matrix.mul_add]
  abel

/-! ## The interference has low rank -/

/-- A matrix that is zero outside a few rows and a few columns has low rank. -/
theorem rank_le_of_support {R C : Type} [Fintype R] [Fintype C] (N : Matrix R C F) (rows : Finset R)
    (columns : Finset C) (zero : ∀ r ∉ rows, ∀ c ∉ columns, N r c = 0) : N.rank ≤ #rows + #columns := by
  classical
  let inRows : Matrix R C F := of fun r c => if r ∈ rows then N r c else 0
  have few_rows : inRows.rank ≤ #rows := rank_le_card_of_row_eq_zero rows fun r outside => by
    ext c
    simp [inRows, outside]
  have few_columns : (N - inRows).rank ≤ #columns := rank_le_card_of_col_eq_zero columns fun c outside r => by
    by_cases mem : r ∈ rows
    · simp [inRows, mem]
    · simp [inRows, zero r mem c outside]
  simpa using (rank_add_le inRows (N - inRows)).trans (add_le_add few_rows few_columns)

/-- The bound on the rank of the interference, for operators from side `s` to side `t`. -/
def interferenceRank (M d s t : ℕ) : ℕ := exceptionalCount M d * (6 * s + t)

/-- **Far keys contribute a matrix of low rank,** because what they put in a row that is not low comes from high
rows. -/
theorem rank_contribution_le [Fintype T] {j : J} {keys : Finset J} (far : ∀ k ∈ keys, Far (name j) (name k))
    (A : J → Fin 6 → Matrix T S F) :
    (contribution name M j keys A).rank ≤ interferenceRank M d (Fintype.card S) (Fintype.card T) := calc
  _ ≤ #((univ : Finset T) ×ˢ exceptional M (name j)) +
      #((univ : Finset (Fin 6)) ×ˢ (univ : Finset S) ×ˢ exceptional M (name j)) := by
    refine rank_le_of_support _ _ _ fun (t, v) row (i, s, u) column => sum_eq_zero fun k mem => ite_eq_right fun step => ?_
    simp only [mem_product, mem_univ, true_and] at row column
    exact (exceptional_of_step (far k mem) step).elim row column
  _ = #(exceptional M (name j)) * (6 * Fintype.card S + Fintype.card T) := by
    simp only [card_product, card_univ, Fintype.card_fin]
    ring
  _ ≤ _ := Nat.mul_le_mul_right _ (card_exceptional_le_count _)

end OilAndVinegar.Mosaic
