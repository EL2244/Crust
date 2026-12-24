import Mathlib
import SearchToDecision.Definitions
import Shared.Complexity.Bits.Basic

/-!
# Codes, masks, moves and the staircase (Sections 7.2 and 7.3)

Masks, echelon form and the two problems are those of the companion note 000046, in `SearchToDecision.Definitions`. Groups act
on the right, as in the paper, and `x <• g` is Mathlib's notation for `xg`.

The codes have length `n` and dimension `k`, and the staircase has `L = k` steps. The paper takes `k = ⌊n/2⌋`.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography Matrix
open SearchToDecision (MonomialMap equivalentCodes independentCodes present)
open scoped RightActions

/-- A code of length `n` and dimension `k`: a subspace of `Fⁿ`. -/
@[ext] structure Code (F : Type) [Field F] (n k : ℕ) where
  words : LinearCode F (Fin n)
  dimension : words.dim = k

/-- A mask is a permutation of the columns and `n` nonzero scalars. -/
abbrev Mask (F : Type) [Field F] (n : ℕ) : Type := MonomialMap F (Fin n)

/-- **The decision assumption (Definition 7.1).** A masked copy of a code looks like an unrelated code. That is,
`(C, Cg) ≈ (C, C')`, for uniform codes `C, C'` and a uniform mask `g`. -/
def DCE (F : Type) [Field F] [Fintype F] [Bits F] (n k S : ℕ) (ε : ℝ) : Prop :=
  (equivalentCodes F n k).map (present k) ≈[S, ε] (independentCodes F n k).map (present k)

variable {F : Type} [Field F] {n k : ℕ}

/-- The generator matrix in reduced row echelon form. Every code has exactly one (`isReducedRowEchelon_matrix`,
`ofGenerator_matrix` and `matrix_eq`, in `Codes/Action`). -/
def Code.matrix (x : Code F n k) : Matrix (Fin k) (Fin n) F := SearchToDecision.echelon k x.words

/-- A code is always written as that matrix, which does not show how the code was computed. -/
instance [Bits F] : Bits (Code F n k) := .comap Code.matrix

/-- An invertible matrix is written entry by entry. -/
scoped instance [Bits F] : Bits (GL (Fin n) F) := .comap Units.val

open scoped Pointwise in
/-- An invertible matrix `g` takes the code `x` to the code `xg = {vg : v ∈ x}`. -/
instance : MulAction (GL (Fin n) F)ᵐᵒᵖ (Code F n k) where
  smul g x := ⟨x.words <• g.unop.val, (x.words.equivMapOfInjective g.unop.val.vecMulLinear
    (vecMul_injective_of_isUnit g.unop.isUnit)).finrank_eq.symm.trans x.dimension⟩
  one_smul x := Code.ext (one_smul _ x.words)
  mul_smul g h x := Code.ext (op_smul_mul x.words h.unop.val g.unop.val)

/-- The matrix of a mask is invertible. -/
def Mask.toGL (g : Mask F n) : GL (Fin n) F := GeneralLinearGroup.mkOfDetNeZero g.matrix <| by
  have : g.matrix = (diagonal fun j => (g.scalar j : F)).submatrix g.perm.symm id := by
    ext i j
    by_cases h : i = g.perm j <;> simp [MonomialMap.matrix, Equiv.symm_apply_eq, h]
  rw [this, det_permute, det_diagonal]
  exact mul_ne_zero ((Units.isUnit _).map (Int.castRingHom F)).ne_zero (Finset.prod_ne_zero_iff.2 (by simp))

/-- A mask acts by its matrix. -/
instance : SMul (Mask F n)ᵐᵒᵖ (Code F n k) := ⟨fun g x => x <• g.unop.toGL⟩

/-! ## Moves -/

/-- The set `U` of indices of moves: `none` is "stay", and the others are triples `(i, j, c)`. -/
abbrev MoveIndex (F : Type) (n : ℕ) : Type := Option (Fin n × Fin n × F)

/-- The size of `U`. -/
def numMoves (F : Type) [Fintype F] (n : ℕ) : ℕ := Fintype.card F * n ^ 2 + 1

/-- The move `(i, j, c)` subtracts `c` times column `i` from column `j`. It does nothing if `i = j`. -/
def move : MoveIndex F n → GL (Fin n) F
  | none => 1
  | some (i, j, c) => if h : i = j then 1 else GeneralLinearGroup.mkOfDetNeZero (transvection i j (-c)) (by simp [h])

/-! ## The staircase -/

scoped instance [lt : Fact (k < n)] : Fact (k ≤ n) := ⟨lt.out.le⟩
scoped instance : Fact (n / 2 ≤ n) := ⟨n.div_le_self 2⟩

/-- The matrix `[I | A]`. -/
def baseMatrix (A : Matrix (Fin k) (Fin (n - k)) F) : Matrix (Fin k) (Fin n) F :=
  .of fun r l => if h : l.val < k then (if r.val = l.val then 1 else 0) else A r ⟨l.val - k, by omega⟩

/-- The base code `x₀` is its row space. -/
def baseCode [le : Fact (k ≤ n)] (A : Matrix (Fin k) (Fin (n - k)) F) : Code F n k where
  words := LinearCode.ofGenerator (baseMatrix A)
  dimension := by
    refine (finrank_span_eq_card (.of_comp (LinearMap.funLeft F F (Fin.castLE le.out)) ?_)).trans (Fintype.card_fin k)
    convert (Pi.basisFun F (Fin k)).linearIndependent
    ext r l
    simp [baseMatrix, Pi.single_apply, Fin.ext_iff, eq_comm]

/-- The stair `x_t`: the first `t` entries of the last column of the base code are set to zero. -/
def stair [Fact (k ≤ n)] (A : Matrix (Fin k) (Fin (n - k)) F) (t : ℕ) : Code F n k :=
  baseCode (.of fun r l => if l.val + 1 = n - k ∧ r.val < t then 0 else A r l)

open scoped Classical in
/-- The test `Z`, which recognizes the bottom of the staircase under any mask. -/
def hasZeroColumn (x : Code F n k) : Bool := ∃ j, ∀ v ∈ x.words, v j = 0

variable (F n k) in
/-- The probability `δ` that the base code itself has a zero column. -/
def zeroColumnChance [Finite F] [Fact (k ≤ n)] : ℝ :=
  (unif (Matrix (Fin k) (Fin (n - k)) F)).pr fun A => hasZeroColumn (baseCode A)

/-- The index `idx(t, g)` of the move that leads from `x_t g` to `x_(t+1) g`. It is "stay" at the bottom. -/
def correctIndex (A : Matrix (Fin k) (Fin (n - k)) F) (t : ℕ) (g : Mask F n) : MoveIndex F n :=
  if h : t < k ∧ t < n then
    let last : Fin n := ⟨n - 1, by omega⟩
    let i := g.perm.symm ⟨t, h.2⟩
    let j := g.perm.symm last
    some (i, j, baseMatrix A ⟨t, h.1⟩ last * g.scalar j / g.scalar i)
  else none

end WalkingOut
