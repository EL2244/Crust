import DenseCNF.Lines
import DenseCNF.Criterion.Closures
/-!
# The closure for blocks (Proposition 11.1, first step)

The variables are the pairs `(i, j)` of a block `i` and a bit `j`. The closure answers the whole of any set of blocks on
which the adversary holds as many equations as there are blocks.
-/
noncomputable section
namespace DenseCNF.Blocks
open Finset

variable {Block Bit : Type} [Fintype Block] [Fintype Bit]

/-- The forms in the bits of the blocks `T`. -/
def blockSpace (T : Finset Block) : Space (Form (Block × Bit)) := formsOn (T ×ˢ univ)

theorem mem_blockSpace {T : Finset Block} {f : Form (Block × Bit)} :
    f ∈ blockSpace T ↔ ∀ v, v.1 ∉ T → f v = 0 := by simp [blockSpace]

theorem blockSpace_mono {T T' : Finset Block} (h : T ⊆ T') : blockSpace (Bit := Bit) T ≤ blockSpace T' :=
  formsOn_mono (product_subset_product_left h)

variable [DecidableEq Block] [DecidableEq Bit]

theorem single_mem_blockSpace {T : Finset Block} {v : Block × Bit} (h : v.1 ∈ T) : Pi.single v 1 ∈ blockSpace T :=
  single_mem_formsOn (by simpa using h)

theorem dim_blockSpace (T : Finset Block) : dim (blockSpace (Bit := Bit) T) = #T * Fintype.card Bit := by
  simp [blockSpace, dim_formsOn]

theorem sup_blockSpace (T : Finset Block) : (T.sup fun i => blockSpace {i}) = blockSpace (Bit := Bit) T := by
  induction T using Finset.induction_on with
  | empty => simp [blockSpace]
  | insert i T _ ih => rw [sup_insert, ih, insert_eq]; simp only [blockSpace, union_product, formsOn_union]

variable {X Y : Space (Form (Block × Bit))}

omit [DecidableEq Block] in
private theorem card_le_half (T : Finset Block) : #T ≤ (2 * Fintype.card Block : ℝ) / 2 := by
  simpa using card_le_univ T

/-- Lemma 8.8, with the weight `b - 1` for each block and no limit on the number of blocks. -/
theorem exists_fullBlocks (X : Space (Form (Block × Bit))) :
    ∃ T, Forced (fun i : Block => blockSpace {i}) (fun _ => Fintype.card Bit - 1) (2 * Fintype.card Block) X T :=
  exists_forced (by simp) fun T _ => card_le_half T

/-- The paper's `T(X)`: the blocks that are answered in full along with `X`. -/
def fullBlocks (X : Space (Form (Block × Bit))) : Finset Block := (exists_fullBlocks X).choose

def cl (X : Space (Form (Block × Bit))) : Space (Form (Block × Bit)) := X ⊔ blockSpace (fullBlocks X)

theorem card_fullBlocks_le (X : Space (Form (Block × Bit))) : (#(fullBlocks X) : ℝ) ≤ dim X := by
  have nonneg : 0 ≤ deficit _ _ X (fullBlocks X) := (exists_fullBlocks X).choose_spec.deficit_nonneg
  have contains : (#(fullBlocks X) * Fintype.card Bit : ℝ) ≤ dim (X ⊔ blockSpace (fullBlocks X)) :=
    mod_cast (dim_blockSpace _).ge.trans (dim_mono le_sup_right)
  rw [deficit, sup_blockSpace, cast_dimOver, sum_const, nsmul_eq_mul] at nonneg
  linarith

theorem dim_cl_le (X : Space (Form (Block × Bit))) [Nonempty Bit] : dim (cl X) ≤ (Fintype.card Bit : ℝ) * dim X := by
  have bound := Forced.dim_le (T := fullBlocks X) (exists_fullBlocks X).choose_spec
  rw [sup_blockSpace, sum_const, nsmul_eq_mul] at bound
  have := mul_le_mul_of_nonneg_right (card_fullBlocks_le X)
    (sub_nonneg.2 (mod_cast Fintype.card_pos : (1 : ℝ) ≤ Fintype.card Bit))
  rw [cl]; linarith

theorem fullBlocks_mono (h : X ≤ cl Y) : fullBlocks X ⊆ fullBlocks Y :=
  (exists_fullBlocks X).choose_spec.subset (exists_fullBlocks Y).choose_spec (by rwa [sup_blockSpace])

theorem cl_le_cl (h : X ≤ cl Y) : cl X ≤ cl Y :=
  _root_.sup_le h (le_sup_of_le_right (blockSpace_mono (fullBlocks_mono h)))

@[simp] theorem fullBlocks_cl : fullBlocks (cl X) = fullBlocks X :=
  (fullBlocks_mono le_rfl).antisymm (fullBlocks_mono (le_sup_left.trans le_sup_left))

@[simp] theorem fullBlocks_bot : fullBlocks (⊥ : Space (Form (Block × Bit))) = ∅ := by
  simpa using card_fullBlocks_le (⊥ : Space (Form (Block × Bit)))

/-- **(11.1).** A closed space has fewer than `|J|` independent equations on any set `J` of further blocks. -/
theorem dim_inf_cl_lt {J : Finset Block} (disjoint : Disjoint J (fullBlocks X)) (nonempty : J.Nonempty) :
    dim (blockSpace J ⊓ cl X) < #J := by
  have spare := Forced.spare (T := fullBlocks X) (exists_fullBlocks X).choose_spec disjoint nonempty (card_le_half J)
  rw [sup_blockSpace, sup_blockSpace, sum_const, nsmul_eq_mul, ← cl] at spare
  have total : (dimOver (blockSpace J) (cl X) + dim (blockSpace J ⊓ cl X) : ℝ) = #J * Fintype.card Bit :=
    mod_cast (dimOver_add_dim_inf _ _).trans (dim_blockSpace J)
  exact (Nat.cast_lt (α := ℝ)).1 (by linarith)

/-- The only variables in a closed space are the bits of its full blocks. -/
theorem mem_fullBlocks {v : Block × Bit} (h : Pi.single v 1 ∈ cl X) : v.1 ∈ fullBlocks X := by
  by_contra outside
  have zero : blockSpace {v.1} ⊓ cl X = ⊥ :=
    dim_eq_zero.1 (by simpa using dim_inf_cl_lt (disjoint_singleton_left.2 outside) (singleton_nonempty _))
  simpa using congrFun (zero.le ⟨single_mem_blockSpace (mem_singleton_self _), h⟩) v

end DenseCNF.Blocks
