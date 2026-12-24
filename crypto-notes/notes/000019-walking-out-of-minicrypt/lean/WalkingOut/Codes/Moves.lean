import WalkingOut.Codes.Action
import Shared.Probability.Part

/-!
# Moves and the staircase (Section 7.3)

Moves do not commute with masks. But a move seen through a mask is another move (`mask_mul_move`), so Alice can make the
right move on a code whose mask she does not know, by making all of them. The moves lead down a staircase whose bottom
can be recognized under any mask, and whose top almost never looks like the bottom.
-/

noncomputable section
namespace WalkingOut
open Matrix LinearCode
open Fintype (card)
open scoped RightActions

variable {F : Type} [Field F] {n k : ℕ}

/-! ## Moves -/

/-- There are `q n² + 1` moves. -/
theorem card_moveIndex (F : Type) [Fintype F] (n : ℕ) : card (MoveIndex F n) = numMoves F n := by
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, numMoves]
  ring

@[simp] theorem move_none : move (none : MoveIndex F n) = 1 := rfl

theorem coe_move (i j : Fin n) (c : F) : (move (some (i, j, c))).val = if i = j then 1 else transvection i j (-c) := by
  rw [move]
  split_ifs <;> rfl

/-- What a move does to a matrix. -/
theorem mul_move_apply {ρ : Type} (G : Matrix ρ (Fin n) F) (i j : Fin n) (c : F) (r : ρ) (l : Fin n) :
    (G * (move (some (i, j, c))).val) r l = if l = j ∧ i ≠ j then G r j - c * G r i else G r l := by
  by_cases same : i = j <;> by_cases target : l = j <;> simp [coe_move, same, target, sub_eq_add_neg]

/-- **A move seen through a mask is another move.** The mask relabels its two columns and rescales its coefficient. -/
theorem mask_mul_move (g : Mask F n) (i j : Fin n) (c : F) :
    g.toGL * move (some (i, j, c * g.scalar j / g.scalar i)) = move (some (g.perm i, g.perm j, c)) * g.toGL := by
  have on_matrices (G : Matrix (Fin n) (Fin n) F) :
      G * g.matrix * (move (some (i, j, c * g.scalar j / g.scalar i))).val =
        G * (move (some (g.perm i, g.perm j, c))).val * g.matrix := by
    ext r l
    simp only [mul_move_apply, g.mul_matrix_apply, g.perm.injective.eq_iff, g.perm.injective.ne_iff]
    split_ifs with changed
    · rw [changed.1]
      field_simp
    · rfl
  exact Units.ext (by simpa using on_matrices 1)

/-! ## Base codes -/

theorem baseMatrix_left (A : Matrix (Fin k) (Fin (n - k)) F) (r : Fin k) {l : Fin n} (left : l.val < k) :
    baseMatrix A r l = if r.val = l.val then 1 else 0 := dite_eq_left left

@[simp] theorem baseMatrix_right (A : Matrix (Fin k) (Fin (n - k)) F) (r : Fin k) (l : Fin (n - k)) :
    baseMatrix A r ⟨k + l, by omega⟩ = A r l := by
  simp [baseMatrix]

/-- The last `n - k` columns of the matrix of a code. -/
def Code.rightPart (x : Code F n k) : Matrix (Fin k) (Fin (n - k)) F := .of fun r l => x.matrix r ⟨k + l, by omega⟩

section
variable [le : Fact (k ≤ n)] (A : Matrix (Fin k) (Fin (n - k)) F)

theorem baseMatrix_submatrix : (baseMatrix A).submatrix id (Fin.castLE le.out) = 1 := by
  ext r l
  simp [baseMatrix, one_apply, Fin.ext_iff]

/-- The matrix `[I | A]` is already in reduced row echelon form. -/
@[simp] theorem matrix_baseCode : (baseCode A).matrix = baseMatrix A :=
  Code.matrix_eq (SearchToDecision.isReducedRowEchelon_of_pivots (Fin.strictMono_castLE le.out) (baseMatrix_submatrix A)
    fun r l (earlier : l.val < r.val) => by rw [baseMatrix_left A r (by omega), ite_eq_right (by omega)]) rfl

/-- So `A` can be read from the base code. -/
@[simp] theorem rightPart_baseCode : (baseCode A).rightPart = A := by
  ext r l
  simp [Code.rightPart]

@[simp] theorem stair_zero : stair A 0 = baseCode A := congrArg baseCode (by ext; simp)

end

/-! ## The staircase -/

/-- The matrix of a stair. -/
theorem matrix_stair [lt : Fact (k < n)] (A : Matrix (Fin k) (Fin (n - k)) F) (t : ℕ) (r : Fin k) (l : Fin n) :
    (stair A t).matrix r l = if l.val + 1 = n ∧ r.val < t then 0 else baseMatrix A r l := by
  have := lt.out
  simp only [stair, matrix_baseCode, baseMatrix, of_apply]
  grind

/-- Column `t` of a stair is the `t`-th unit vector, so one move clears entry `t` of the last column. -/
theorem stair_smul_move [lt : Fact (k < n)] (A : Matrix (Fin k) (Fin (n - k)) F) (t : Fin k) (i last : Fin n)
    (column : i.val = t) (is_last : last.val + 1 = n) :
    stair A t <• move (some (i, last, baseMatrix A t last)) = stair A (t + 1) := by
  have := lt.out
  have matrices : (stair A t).matrix * (move (some (i, last, baseMatrix A t last))).val = (stair A (t + 1)).matrix := by
    ext r l
    simp only [mul_move_apply, matrix_stair, baseMatrix_left A r (show i.val < k by omega)]
    grind
  exact Code.ext (by rw [← Code.ofGenerator_mul (Code.ofGenerator_matrix _), matrices, Code.ofGenerator_matrix])

/-- **Lemma 7.2 (moves under a mask).** The move at the correct index takes `x_t g` to `x_(t+1) g`. -/
theorem moves_under_a_mask [lt : Fact (k < n)] (A : Matrix (Fin k) (Fin (n - k)) F) (g : Mask F n) {t : ℕ}
    (above : t < k) : stair A t <• g <• move (correctIndex A t g) = stair A (t + 1) <• g := by
  have := lt.out
  have unmasked := stair_smul_move A ⟨t, above⟩ ⟨t, by omega⟩ ⟨n - 1, by omega⟩ rfl (Nat.sub_add_cancel (by omega))
  rw [correctIndex, dite_eq_left ⟨above, by omega⟩, Code.smul_mask, Code.smul_mask, op_smul_op_smul, mask_mul_move,
    op_smul_mul, g.perm.apply_symm_apply, g.perm.apply_symm_apply, unmasked]

/-! ## The test for the bottom -/

theorem hasZeroColumn_iff {x : Code F n k} : hasZeroColumn x ↔ ∃ j, ∀ v ∈ x.words, v j = 0 := by
  simp [hasZeroColumn]

/-- A zero column shows in any generator matrix. -/
theorem hasZeroColumn_iff_of_generates {x : Code F n k} {G : Matrix (Fin k) (Fin n) F}
    (generates : ofGenerator G = x.words) : hasZeroColumn x ↔ ∃ j, ∀ r, G r j = 0 := by
  rw [hasZeroColumn_iff, ← generates]
  exact exists_congr fun j => ofGenerator_le (C := LinearMap.ker (LinearMap.proj j))

theorem hasZeroColumn_iff_matrix {x : Code F n k} : hasZeroColumn x ↔ ∃ j, ∀ r, x.matrix r j = 0 :=
  hasZeroColumn_iff_of_generates x.ofGenerator_matrix

/-- No mask can hide a zero column, or make one. -/
@[simp] theorem hasZeroColumn_mask (x : Code F n k) (g : Mask F n) : hasZeroColumn (x <• g) = hasZeroColumn x := by
  rw [Bool.eq_iff_iff, Code.smul_mask, hasZeroColumn_iff_of_generates (Code.ofGenerator_mul x.ofGenerator_matrix _),
    hasZeroColumn_iff_matrix, g.perm.surjective.exists (p := fun j => ∀ r, x.matrix r j = 0)]
  simp

/-- The bottom stair `x_L` has a zero column. -/
@[simp] theorem bottom_has_zero_column [lt : Fact (k < n)] (A : Matrix (Fin k) (Fin (n - k)) F) :
    hasZeroColumn (stair A k) := by
  have := lt.out
  exact hasZeroColumn_iff_matrix.2 ⟨⟨n - 1, by omega⟩, fun r => by rw [matrix_stair, ite_eq_left (by simp; omega)]⟩

variable (F n k) in
/-- The base code has one with probability `δ ≤ (n - k) q^(-k)`, since it would be one of the `n - k` columns of `A`. -/
theorem zero_column_is_rare [Fintype F] [le : Fact (k ≤ n)] : zeroColumnChance F n k ≤ (n - k) / (card F : ℝ) ^ k := by
  have column_of_A (A : Matrix (Fin k) (Fin (n - k)) F) (zero : hasZeroColumn (baseCode A)) : ∃ l, ∀ r, A r l = 0 := by
    obtain ⟨l, zero⟩ := (hasZeroColumn_iff_of_generates (G := baseMatrix A) rfl).1 zero
    have right : ¬l.val < k := fun left => by simpa [baseMatrix_left A _ left] using zero ⟨l, left⟩
    exact ⟨⟨l - k, by omega⟩, fun r => by simpa [baseMatrix, right] using zero r⟩
  have one_column (l : Fin (n - k)) :
      ((unif (Matrix (Fin k) (Fin (n - k)) F)).pr fun A => ∀ r, A r l = 0) = (1 / card F) ^ k :=
    (pr_unif_forall fun row : Fin (n - k) → F => row l = 0).trans
      (by rw [pr_eq_of_unif (law_apply l) (0 : F), Fintype.card_fin])
  calc zeroColumnChance F n k
    _ ≤ card (Fin (n - k)) * (1 / card F) ^ k :=
      (Law.pr_mono _ column_of_A).trans (Law.pr_exists_le_card_mul_const _ fun l => (one_column l).le)
    _ = (n - k) / (card F : ℝ) ^ k := by simp [le.out, div_eq_mul_inv]

end WalkingOut
