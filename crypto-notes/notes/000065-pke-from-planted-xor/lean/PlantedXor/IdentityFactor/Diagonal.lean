import PlantedXor.Factoring.Grid
import PlantedXor.IdentityFactor.Computation
import PlantedXor.Masking.Decomposable

/-!
# Block-diagonal matrices (Lemma 14.3)

A block-diagonal matrix with very many blocks needs no identity factor. Its blocks can be laid out in a grid, sorted by
distance, in such a way that a few copies of the grid contain the matrix and are together hardly larger than it.
-/

noncomputable section
namespace PlantedXor.IdentityFactor
open Complexity Cryptography Filter Matrix
open scoped Kronecker

section
variable {A B Z W : Type} {b n : ℕ}

/-- The matrix `T°`. The block for the points `u`, `u'` lies in the block row `(u, s)` and the block column `(u', s)`, where
`s` is their squared distance. -/
def layOut (M : Grid b n × Grid b n → Matrix A B F2) :
    Matrix (A × Grid b n × Fin (b * n ^ 2 + 1)) (B × Grid b n × Fin (b * n ^ 2 + 1)) F2 :=
  of fun x y => if x.2.2 = sqDist (x.2.1, y.2.1) ∧ y.2.2 = sqDist (x.2.1, y.2.1) then M (x.2.1, y.2.1) x.1 y.1 else 0

/-- **Lemma 14.3.** Each block is read from the copy of the grid that is named by the midpoint of its two points. By strict
convexity, the blocks that are read from one copy do not interfere. -/
theorem blockDiagonal_eq_layOut (M : Grid b n × Grid b n → Matrix A B F2) :
    blockDiagonal M = (layOut M ⊗ₖ (1 : Matrix (Grid b (2 * n + 1)) (Grid b (2 * n + 1)) F2)).submatrix
      (fun x => ((x.1, x.2.1, sqDist x.2), waypoint 2 1 x.2)) fun y => ((y.1, y.2.2, sqDist y.2), waypoint 2 1 y.2) := by
  ext ⟨x, z⟩ ⟨y, z'⟩
  simp only [blockDiagonal_apply, submatrix_apply, kroneckerMap_apply, layOut, of_apply, Matrix.one_apply]
  obtain rfl | differ := eq_or_ne z z'
  · simp
  · rw [ite_eq_right differ]
    split_ifs with distances midpoints
    · exact absurd (eq_of_midpoint_eq midpoints distances.1 distances.2) differ
    all_goals simp

/-- Cutting each block into groups of columns: the matrix is `[I ⋯ I]` times a matrix with more and narrower blocks. -/
theorem blockDiagonal_eq_narrow [Fintype A] [Fintype Z] [Fintype W] [DecidableEq A] [DecidableEq Z] [DecidableEq W]
    (M : Z → Matrix A (B × W) F2) :
    blockDiagonal M = ((of fun (x : A × Z) (y : A × Z × W) => if x = (y.1, y.2.1) then (1 : F2) else 0) *
      blockDiagonal fun z : Z × W => of fun x y => M z.1 x (y, z.2)).submatrix (fun x => x)
        fun y => (y.1.1, y.2, y.1.2) := by
  ext ⟨x, z⟩ ⟨⟨y, w⟩, z'⟩
  rw [submatrix_apply, Matrix.mul_apply, Finset.sum_eq_single (x, z, w)]
  · simp [blockDiagonal_apply]
  · grind [of_apply, blockDiagonal_apply]
  · simp

end

variable {D : ℕ} {α : Type} [Setting D α]

/-- Every family of block-diagonal matrices can be decomposed. The members are indexed by `J` and the blocks by `Z`. -/
def DiagonalDecomposable (J Z A B : α → Type) [∀ a, Coded (J a)] [∀ a, Coded (Z a)] [∀ a, Coded (A a)] [∀ a, Coded (B a)]
    [∀ a, Fintype (J a)] [∀ a, Fintype (Z a)] [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, DecidableEq (Z a)]
    (κ e : ℕ) : Prop :=
  Decomposable (fun a (_ : Unit) (M : J a → Z a → Matrix (A a) (B a) F2) j => blockDiagonal (M j)) κ e

variable {J Z A B Z' A' B' W : α → Type} [∀ a, Coded (J a)] [∀ a, Coded (Z a)] [∀ a, Coded (A a)] [∀ a, Coded (B a)]
  [∀ a, Coded (Z' a)] [∀ a, Coded (A' a)] [∀ a, Coded (B' a)] [∀ a, Coded (W a)] [∀ a, Fintype (J a)] [∀ a, Fintype (Z a)]
  [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (Z' a)] [∀ a, Fintype (A' a)] [∀ a, Fintype (B' a)]
  [∀ a, Fintype (W a)] [∀ a, DecidableEq (Z a)] [∀ a, DecidableEq (Z' a)] [∀ a, DecidableEq (W a)] {κ e b : ℕ}

/-- If enough copies of the grid can be decomposed, then so can the block-diagonal matrix. -/
theorem DiagonalDecomposable.of_copies (hJ : Listed code J) (hA : Listed code A) (hB : Listed code B)
    (h : Decomposable (fun a (_ : Unit) (U : J a → Matrix (A a × Grid b (q a) × Fin (b * q a ^ 2 + 1))
      (B a × Grid b (q a) × Fin (b * q a ^ 2 + 1)) F2) j =>
        U j ⊗ₖ (1 : Matrix (Grid b (2 * q a + 1)) (Grid b (2 * q a + 1)) F2)) κ e) :
    DiagonalDecomposable J (fun a => Grid b (q a) × Grid b (q a)) A B κ e := by
  have grid := (Sized.grid (α := α) b).listed
  have laid := h.comap (fun (_ : α) (p : Unit) => p)
    fun a _ (M : J a → Grid b (q a) × Grid b (q a) → Matrix (A a) (B a) F2) j => layOut (M j)
  exact (laid.submatrix (fun _ j => j)
    (fun a (x : A a × Grid b (q a) × Grid b (q a)) => ((x.1, x.2.1, sqDist x.2), waypoint 2 1 x.2))
    fun a (y : B a × Grid b (q a) × Grid b (q a)) => ((y.1, y.2.2, sqDist y.2), waypoint 2 1 y.2)).congr
    (.of_forall fun _ _ M j => blockDiagonal_eq_layOut (M j))

/-- The index set `A` can be identified with a part of `A'`. -/
structure PartOf (A A' : α → Type) [∀ a, Coded (A a)] [∀ a, Coded (A' a)] [∀ a, Fintype (A a)] [∀ a, Fintype (A' a)] :
    Prop where
  part : Listed code A
  whole : Listed code A'
  nonempty : ∀ a, Nonempty (A a)
  card_le : ∀ a, Nat.card (A a) ≤ Nat.card (A' a)

theorem PartOf.exists_retraction (h : PartOf A A') :
    ∃ (into : ∀ a, A a → A' a) (back : ∀ a, A' a → A a), Fast into ∧ Fast back ∧
      ∀ a, Function.LeftInverse (back a) (into a) :=
  have := h.nonempty
  let ⟨into, back, hinto, hback, inverse⟩ := h.part.exists_retraction h.whole h.card_le
  ⟨into, back, hinto.unlam, hback.unlam, inverse⟩

/-- There may be fewer blocks, and smaller ones. -/
theorem DiagonalDecomposable.restrict (h : DiagonalDecomposable J Z' A' B' κ e) (hJ : Listed code J) (hZ : PartOf Z Z')
    (hA : PartOf A A') (hB : PartOf B B') : DiagonalDecomposable J Z A B κ e := by
  obtain ⟨block, block', hblock, hblock', blocks⟩ := hZ.exists_retraction
  obtain ⟨row, row', hrow, hrow', rows⟩ := hA.exists_retraction
  obtain ⟨col, col', hcol, hcol', cols⟩ := hB.exists_retraction
  obtain ⟨hZ, hZ', -, -⟩ := hZ
  obtain ⟨hA, hA', -, -⟩ := hA
  obtain ⟨hB, hB', -, -⟩ := hB
  have extended := Decomposable.comap h (fun (_ : α) (p : Unit) => p)
    fun a _ (M : J a → Z a → Matrix (A a) (B a) F2) j z => of fun x y => M j (block' a z) (row' a x) (col' a y)
  refine (extended.submatrix (fun _ j => j) (fun a (x : A a × Z a) => (row a x.1, block a x.2))
    fun a (y : B a × Z a) => (col a y.1, block a y.2)).congr (.of_forall fun a _ M j => ?_)
  ext x y
  simp only [blockDiagonal_apply, submatrix_apply, of_apply, (blocks a).injective.eq_iff, blocks a _, rows a _, cols a _]

/-- Wide blocks are cut into narrow ones. -/
theorem DiagonalDecomposable.wider [∀ a, DecidableEq (A a)] (h : DiagonalDecomposable J (fun a => Z a × W a) A B κ e)
    (hJ : Listed code J) (hZ : Listed code Z) (hW : Listed code W) (hA : Listed code A) (hB : Listed code B) :
    DiagonalDecomposable J Z A (fun a => B a × W a) κ e := by
  have narrow := Decomposable.comap h (fun (_ : α) (p : Unit) => p)
    fun a _ (M : J a → Z a → Matrix (A a) (B a × W a) F2) j z => of fun x y => M j z.1 x (y, z.2)
  have summed := narrow.map (e' := e)
    (fun a _ U j => (of fun (x : A a × Z a) (y : A a × Z a × W a) => if x = (y.1, y.2.1) then (1 : F2) else 0) * U j)
    (fun _ _ _ _ _ => Matrix.mul_add _ _ _) (.of_forall fun _ _ _ _ low j => (rank_mul_le_right _ _).trans (low j))
  exact (summed.submatrix (fun _ j => j) (fun _ x => x) fun a (y : (B a × W a) × Z a) => (y.1.1, y.2, y.1.2)).congr
    (.of_forall fun _ _ M j => blockDiagonal_eq_narrow (M j))

end PlantedXor.IdentityFactor
