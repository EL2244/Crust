import Mathlib
import Shared.LinearAlgebra.Rank

/-!
# Dimensions, and blocks of a matrix

Dimensions are real numbers here, so that they can be subtracted and averaged. A block of a matrix keeps the size of the
whole matrix and is filled up with zeros.
-/

noncomputable section
namespace Forrelation
open Finset Matrix

variable {K : Type} [Field K]

section Dimension
variable {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- The dimension of a subspace. -/
def dim (U : Submodule K V) : ℝ := Module.finrank K U

theorem dim_nonneg (U : Submodule K V) : 0 ≤ dim U := Nat.cast_nonneg _

@[simp] theorem dim_bot : dim (⊥ : Submodule K V) = 0 := by simp [dim]

theorem dim_span_singleton_le (v : V) : dim (Submodule.span K {v}) ≤ 1 :=
  Nat.cast_le_one.2 ((finrank_span_le_card {v}).trans (by simp))

variable [FiniteDimensional K V]

theorem dim_mono {U U' : Submodule K V} (h : U ≤ U') : dim U ≤ dim U' := Nat.cast_le.2 (Submodule.finrank_mono h)

theorem dim_sup (U U' : Submodule K V) : dim (U ⊔ U') = dim U + dim U' - dim (U ⊓ U') :=
  eq_sub_of_add_eq <| by simp only [dim, ← Nat.cast_add, Submodule.finrank_sup_add_finrank_inf_eq]

theorem dim_map (f : V →ₗ[K] V') (U : Submodule K V) : dim (U.map f) = dim U - dim (U ⊓ LinearMap.ker f) :=
  eq_sub_of_add_eq <| by simp only [dim, ← Nat.cast_add, Submodule.finrank_map_add_finrank_inf_ker]

theorem dim_pi {L : Type} [Fintype L] (U : L → Submodule K V) : dim (Submodule.pi Set.univ U) = ∑ l, dim (U l) := by
  let e : Submodule.pi Set.univ U ≃ₗ[K] ∀ l, U l :=
    { toFun := fun f l => ⟨f.1 l, f.2 l trivial⟩, invFun := fun f => ⟨fun l => f l, fun l _ => (f l).2⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  simp only [dim, e.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]

end Dimension

variable {m : Type} {R C S S' : Set m} {B : Matrix m m K}

/-! ## Blocks -/

open Classical in
/-- The entries of `B` in the rows `R` and the columns `C`. -/
def block (R C : Set m) (B : Matrix m m K) : Matrix m m K := of fun t' t => if t' ∈ R ∧ t ∈ C then B t' t else 0

theorem block_ne_zero {t' t : m} : block R C B t' t ≠ 0 ↔ t' ∈ R ∧ t ∈ C ∧ B t' t ≠ 0 := by
  simp [block]

/-- Only the nonzero entries matter. -/
theorem block_congr {R' C' : Set m} (h : ∀ t' t, B t' t ≠ 0 → (t' ∈ R ∧ t ∈ C ↔ t' ∈ R' ∧ t ∈ C')) :
    block R C B = block R' C' B := by
  ext t' t
  have := h t' t
  simp only [block, of_apply]
  grind

theorem block_block (R C R' C' : Set m) (B : Matrix m m K) : block R' C' (block R C B) = block (R ∩ R') (C ∩ C') B := by
  ext t' t
  simp only [block, of_apply, Set.mem_inter_iff]
  grind

variable [Fintype m]

/-- A block of a product needs only the intermediate indices that link its columns to its rows. -/
theorem block_mul {A : Matrix m m K} (I : Set m) (links : ∀ t' x t, t' ∈ R → t ∈ C → A t' x ≠ 0 → B x t ≠ 0 → x ∈ I) :
    block R C (A * B) = block R I A * block I C B := by
  ext t' t
  simp only [block, Matrix.mul_apply, of_apply]
  split_ifs with mem
  · refine sum_congr rfl fun x _ => ?_
    by_cases inside : x ∈ I
    · simp [mem, inside]
    · simpa [inside, or_iff_not_imp_left] using links t' x t mem.1 mem.2
  · exact (sum_eq_zero fun x _ => by grind).symm

/-! ## Spans of columns

`Pi.spanSubset K S` is the span of the basis vectors in `S`. -/

theorem spanSubset_mono (h : S ⊆ S') : Pi.spanSubset K S ≤ Pi.spanSubset K S' := Submodule.span_mono (Set.image_mono h)

/-- The span of the columns `C` of a matrix. -/
def columnSpan (B : Matrix m m K) (C : Set m) : Submodule K (m → K) := (Pi.spanSubset K C).map B.mulVecLin

theorem columnSpan_mono (B : Matrix m m K) (h : S ⊆ S') : columnSpan B S ≤ columnSpan B S' :=
  Submodule.map_mono (spanSubset_mono h)

theorem columnSpan_eq_span (B : Matrix m m K) (C : Set m) : columnSpan B C = .span K (B.col '' C) := by
  classical
  simp [columnSpan, Pi.spanSubset, Submodule.map_span, Set.image_image]

theorem columnSpan_le_iff {U : Submodule K (m → K)} : columnSpan B C ≤ U ↔ ∀ t ∈ C, B.col t ∈ U := by
  rw [columnSpan_eq_span, Submodule.span_le]
  exact Set.forall_mem_image

theorem columnSpan_le_spanSubset (h : ∀ t' t, B t' t ≠ 0 → t ∈ C → t' ∈ R) : columnSpan B C ≤ Pi.spanSubset K R :=
  columnSpan_le_iff.2 fun t mem => Pi.mem_spanSubset_iff.2 fun t' => not_imp_comm.1 (h t' t · mem)

theorem col_mem_columnSpan {t : m} (h : t ∈ C) : B.col t ∈ columnSpan B C := columnSpan_le_iff.1 le_rfl t h

theorem rank_eq_dim (B : Matrix m m K) : (B.rank : ℝ) = dim (columnSpan B Set.univ) := by
  rw [columnSpan_eq_span, Set.image_univ, rank_eq_finrank_span_cols, dim]

variable [DecidableEq m]

open Classical in
/-- The projection onto the coordinates in `S`. -/
def select (S : Set m) : Matrix m m K := diagonal fun t => if t ∈ S then 1 else 0

theorem block_eq_mul (R C : Set m) (B : Matrix m m K) : block R C B = select R * B * select C := by
  ext t' t
  by_cases row : t' ∈ R <;> by_cases column : t ∈ C <;> simp [block, select, row, column]

theorem ker_select (S : Set m) : LinearMap.ker (select S).mulVecLin = Pi.spanSubset K Sᶜ := by
  ext v
  simp [select, Pi.mem_spanSubset_iff, funext_iff, mulVec_diagonal]

theorem range_select (S : Set m) : LinearMap.range (select S).mulVecLin = Pi.spanSubset K S := by
  refine le_antisymm ?_ fun v hv => ⟨v, funext fun t => ?_⟩
  · rintro _ ⟨v, rfl⟩
    simp +contextual [Pi.mem_spanSubset_iff, select, mulVec_diagonal]
  · by_cases mem : t ∈ S
    · simp [select, mulVec_diagonal, mem]
    · simp [select, mulVec_diagonal, Pi.mem_spanSubset_iff.1 hv t mem]

/-- The rank of a block is the dimension of the span of its columns, less the part of it that vanishes on its rows. -/
theorem rank_block (R C : Set m) (B : Matrix m m K) :
    ((block R C B).rank : ℝ) = dim (columnSpan B C) - dim (columnSpan B C ⊓ Pi.spanSubset K Rᶜ) := by
  rw [← ker_select, ← dim_map, columnSpan, ← range_select, ← LinearMap.range_comp, ← LinearMap.range_comp, ← mulVecLin_mul,
    ← mulVecLin_mul, ← Matrix.mul_assoc, ← block_eq_mul]
  rfl

end Forrelation
