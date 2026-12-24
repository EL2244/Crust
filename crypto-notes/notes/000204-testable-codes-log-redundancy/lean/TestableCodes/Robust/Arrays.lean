import Shared.Algebra.Codes.Defs
import Shared.Probability.Basic

/-!
# Square arrays

A function on a double coset pulls back to a square array `f x y`. Its rows are the functions `f x`, and its columns are
the rows of the transposed array `swap f`.
-/

noncomputable section

namespace TestableCodes.Robust
open Finset Function

variable {H F : Type}

/-- `f` is a word of the **tensor product code**: its columns lie in `C` and its rows lie in `C'`. -/
structure InTensorCode [Field F] (C C' : LinearCode F H) (f : H → H → F) : Prop where
  column : ∀ y, (f · y) ∈ C
  row : ∀ x, f x ∈ C'

theorem InTensorCode.zero [Field F] {C C' : LinearCode F H} : InTensorCode C C' 0 :=
  ⟨fun _ => C.zero_mem, fun _ => C'.zero_mem⟩

variable [Fintype H] [Nonempty H]

/-- The fraction of the entries in which two arrays differ. -/
def entryDist (f f' : H → H → F) : ℝ := (unif (H × H)).pr fun p => f p.1 p.2 ≠ f' p.1 p.2

/-- The fraction of the rows on which two arrays differ. -/
def rowDist (f f' : H → H → F) : ℝ := (unif H).pr fun x => ∃ y, f x y ≠ f' x y

/-- The fraction of the columns on which two arrays differ. -/
def columnDist (f f' : H → H → F) : ℝ := rowDist (swap f) (swap f')

theorem entryDist_swap (f f' : H → H → F) : entryDist (swap f') (swap f) = entryDist f f' :=
  (pr_unif_equiv (Equiv.prodComm H H) _).symm.trans (Law.pr_congr _ fun _ => ne_comm)

theorem entryDist_nonneg (f f' : H → H → F) : 0 ≤ entryDist f f' := Law.pr_nonneg _ _

theorem entryDist_le_one (f f' : H → H → F) : entryDist f f' ≤ 1 := Law.pr_le_one _ _

theorem rowDist_nonneg (f f' : H → H → F) : 0 ≤ rowDist f f' := Law.pr_nonneg _ _

theorem rowDist_le_one (f f' : H → H → F) : rowDist f f' ≤ 1 := Law.pr_le_one _ _

theorem columnDist_le_one (f f' : H → H → F) : columnDist f f' ≤ 1 := Law.pr_le_one _ _

/-- In any one row, the arrays differ only in the columns on which they differ. -/
theorem pr_ne_le_columnDist (f f' : H → H → F) (x : H) : ((unif H).pr fun y => f x y ≠ f' x y) ≤ columnDist f f' :=
  Law.pr_mono _ fun _ ne => ⟨x, ne⟩

theorem pr_le_one_div_iff {E : H → Prop} [DecidablePred E] (k : ℕ) [NeZero k] :
    (unif H).pr E ≤ 1 / k ↔ #{x | E x} * k ≤ Fintype.card H := by
  rw [pr_unif, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 (NeZero.pos k)), one_mul,
    ← Nat.cast_mul, Nat.cast_le]

end TestableCodes.Robust
