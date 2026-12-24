import WalkingOut.Codes.Moves
import Shared.Complexity.PolyTime.Search.Elimination

/-!
# Every code is `k` moves from a zero column, even with masks in between

Any `k + 1` columns of a code satisfy a linear relation. One move removes a column from that relation, and a mask only
relabels and rescales the rest. A relation that involves just one column says that this column is zero.
-/

noncomputable section
namespace WalkingOut.CodeStaircase
open Complexity Finset Matrix
open LinearCode (dual mem_dual)
open scoped Classical RightActions
variable {F : Type} [Field F] {n k : ℕ} {x : Code F n k} {u w : Fin n → F} {g : GL (Fin n) F}

/-- `u` holds the coefficients of a relation among the columns of `x`, so it is a nonzero word of the dual code. The
number of columns in the relation is the weight `hammingNorm u`. -/
structure IsRelation (x : Code F n k) (u : Fin n → F) : Prop where
  nonzero : u ≠ 0
  holds : u ∈ dual x.words

theorem mem_dual_smul : u ∈ dual (x <• g).words ↔ g.val *ᵥ u ∈ dual x.words := by
  simp [mem_dual, Code.mem_words_smul, dotProduct_mulVec]

/-- What becomes of the relation `u` when `g` is applied to the code. -/
def carry (g : GL (Fin n) F) (u : Fin n → F) : Fin n → F := g.val⁻¹ *ᵥ u

theorem carry_eq_iff : carry g u = w ↔ g.val *ᵥ w = u := by
  constructor <;> rintro rfl <;> simp [carry]

theorem IsRelation.carry (relation : IsRelation x u) (g : GL (Fin n) F) : IsRelation (x <• g) (carry g u) where
  nonzero zero := relation.nonzero (by simpa using (carry_eq_iff.1 zero).symm)
  holds := by rw [mem_dual_smul, carry_eq_iff.1 rfl]; exact relation.holds

/-- A relation that involves only one column says that it is zero. -/
theorem IsRelation.zero_column (relation : IsRelation x u) (single : hammingNorm u ≤ 1) : hasZeroColumn x := by
  obtain ⟨j, (involved : u j ≠ 0)⟩ := Function.ne_iff.1 relation.nonzero
  have others (i) (ne : i ≠ j) : u i = 0 := by_contra fun also => ne (card_le_one.1 single i (by simpa) j (by simpa))
  refine hasZeroColumn_iff.2 ⟨j, fun v word => ?_⟩
  have sum := relation.holds v word
  rw [dotProduct, Fintype.sum_eq_single j fun i ne => by rw [others i ne, mul_zero]] at sum
  exact (mul_eq_zero.1 sum).resolve_right involved

/-! ## A mask relabels a relation, and a move shortens it -/

theorem hammingNorm_carry_mask (g : Mask F n) (u : Fin n → F) : hammingNorm (carry g.toGL u) = hammingNorm u := by
  have relabelled : carry g.toGL u = fun j => u (g.perm j) / g.scalar j := carry_eq_iff.2 <| funext fun i => by
    obtain ⟨j, rfl⟩ := g.perm.surjective i
    simp [mulVec, dotProduct, SearchToDecision.MonomialMap.matrix, mul_div_cancel₀]
  rw [relabelled]
  exact card_equiv g.perm (by simp)

/-- The move `m` removes a column from the relation `u`, unless only one is left. -/
def Shortens (m : GL (Fin n) F) (u : Fin n → F) : Prop := hammingNorm (carry m u) ≤ max 1 (hammingNorm u - 1)

/-- Adding the right multiple of column `i` to column `j` passes the term of `i` on to `j`. -/
theorem carry_move {i j : Fin n} (ne : i ≠ j) (involved : u j ≠ 0) :
    carry (move (some (i, j, -(u i / u j)))) u = Function.update u i 0 := by
  rw [carry_eq_iff, coe_move, ite_eq_right ne]
  ext l
  by_cases same : l = i <;> simp [transvection, add_mulVec, single_mulVec, same, ne.symm, involved]

theorem exists_move_shortens (u : Fin n → F) : ∃ index, Shortens (move index) u := by
  obtain single | several := le_or_gt (hammingNorm u) 1
  · exact ⟨none, le_max_of_le_left (by simpa [carry, move] using single)⟩
  obtain ⟨i, first, j, second, ne⟩ := one_lt_card.1 several
  refine ⟨some (i, j, -(u i / u j)), le_max_of_le_right ?_⟩
  rw [carry_move ne (mem_filter.1 second).2]
  refine (card_le_card fun l => ?_).trans_eq (card_erase_of_mem first)
  by_cases same : l = i <;> simp [same]

/-! ## The first relation -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Coded ι] (M : Matrix ι (Fin n) F)

/-- Gaussian elimination gives a matrix whose columns span the solutions of `M u = 0`. Take the first nonzero one. -/
def kernelVector : Fin n → F :=
  (((List.finRange n).map fun j i => kernelProjection M i j).find? fun u => ∃ i, u i ≠ 0).getD fun _ => 0

/-- There is one if there are fewer equations than unknowns. -/
theorem kernelVector_spec (few : Fintype.card ι < n) : kernelVector M ≠ 0 ∧ M *ᵥ kernelVector M = 0 := by
  unfold kernelVector
  cases found : List.find? _ _ with
  | none =>
    obtain ⟨u, nonzero, solves⟩ := rank_lt_card_width_iff.1 (M.rank_le_card_height.trans_lt (by simpa using few))
    have zero : kernelProjection M = 0 := Matrix.ext fun i j => by simp_all
    exact (nonzero (by rw [← kernelProjection_mulVec M solves, zero, zero_mulVec])).elim
  | some u =>
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
    exact ⟨Function.ne_iff.2 (by simpa using List.find?_some found),
      funext fun r => congrFun₂ (mul_kernelProjection M) r j⟩

end

/-- A relation among the first `k + 1` columns. It solves one equation for each row of the generator matrix, and one for
each later column, which says that its coefficient is zero. -/
def firstRelation (x : Code F n k) : Fin n → F :=
  kernelVector (fromRows x.matrix (.of fun (r : Fin (n - (k + 1))) j => if j.val = k + 1 + r then 1 else 0))

theorem firstRelation_spec (lt : k < n) (x : Code F n k) :
    IsRelation x (firstRelation x) ∧ hammingNorm (firstRelation x) ≤ k + 1 := by
  obtain ⟨nonzero, solves⟩ : firstRelation x ≠ 0 ∧ _ *ᵥ firstRelation x = 0 := kernelVector_spec _ (by simp; omega)
  generalize firstRelation x = u at nonzero solves
  have holds : u ∈ dual x.words := by
    rw [← x.ofGenerator_matrix, LinearCode.dual_ofGenerator]
    exact funext fun r => congrFun solves (.inl r)
  have early (j : Fin n) (involved : u j ≠ 0) : j.val < k + 1 := by
    contrapose! involved
    simpa [mulVec, dotProduct, involved, Fin.val_inj] using congrFun solves (.inr ⟨j - (k + 1), by omega⟩)
  refine ⟨⟨nonzero, holds⟩, ?_⟩
  calc hammingNorm u ≤ #(Iic (⟨k, lt⟩ : Fin n)) :=
        card_le_card fun j involved => mem_Iic.2 (Nat.le_of_lt_succ (early j (mem_filter.1 involved).2))
    _ = k + 1 := Fin.card_Iic _

end WalkingOut.CodeStaircase
