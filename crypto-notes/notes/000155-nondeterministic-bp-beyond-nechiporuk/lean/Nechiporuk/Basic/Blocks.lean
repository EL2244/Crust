import Nechiporuk.Basic.Networks
import Shared.LinearAlgebra.Logb

/-!
# Counting subfunctions and the variables of disjoint blocks
-/

namespace Nechiporuk

open Finset Real

variable {ι α : Type}

/-- If the value of `g` can be read off a code, then `g` has no more values than there are codes. -/
theorem ncard_range_le_of_code {X Code : Type} [Nonempty X] [Fintype Code] {g : X → α} (code : X → Code)
    (determines : g.FactorsThrough code) : (Set.range g).ncard ≤ Fintype.card Code := by
  have sub : Set.range g ⊆ (g ∘ Function.invFun code) '' Set.univ :=
    Set.range_subset_iff.2 fun a => ⟨code a, trivial, determines (Function.invFun_eq ⟨a, rfl⟩)⟩
  exact ((Set.ncard_le_ncard sub (Set.finite_univ.image _)).trans (Set.ncard_image_le Set.finite_univ)).trans (by simp)

theorem logb_le_of_le_two_pow {c n : ℕ} (h : c ≤ 2 ^ n) : logb 2 c ≤ n := by
  simpa using logb_natCast_le_logb_natCast one_le_two h

open Classical in
/-- An assignment to the block, extended by zeros. -/
noncomputable def extendBlock {Y : Set ι} (y : Y → Bool) (i : ι) : Bool := if h : i ∈ Y then y ⟨i, h⟩ else false

theorem combine_extendBlock (Y : Set ι) (ρ y : ι → Bool) : combine Y ρ (extendBlock fun i : Y => y i) = combine Y ρ y :=
  funext fun i => by by_cases h : i ∈ Y <;> simp [combine_apply, extendBlock, h]

theorem subfunctionCount_compl (f : BooleanFunction ι) (Y : Set ι) : subfunctionCount fᶜ Y = subfunctionCount f Y := by
  rw [subfunctionCount, subfunctionCount, ← Set.ncard_image_of_injective (Set.range fun ρ y => f (combine Y ρ y))
    compl_injective, ← Set.range_comp]
  rfl

theorem logb_subfunctionCount_le_card [Fintype ι] (f : (ι → Bool) → α) (Y : Set ι) :
    logb 2 (subfunctionCount f Y) ≤ Fintype.card ι := by
  classical
  exact logb_le_of_le_two_pow ((ncard_range_le_of_code id (Function.injective_id.factorsThrough _)).trans (by simp))

theorem logb_subfunctionCount_le_two_pow [Fintype ι] (f : BooleanFunction ι) (Y : Set ι) :
    logb 2 (subfunctionCount f Y) ≤ 2 ^ Y.ncard := by
  classical
  have := ncard_range_le_of_code (g := fun ρ y => f (combine Y ρ y))
    (fun ρ (y : Y → Bool) => f (combine Y ρ (extendBlock y)))
    fun ρ ρ' h => funext fun y => by simpa only [combine_extendBlock] using congrFun h fun i => y i
  exact_mod_cast logb_le_of_le_two_pow (n := 2 ^ Y.ncard) (this.trans (by simp [← Nat.card_coe_set_eq]))

namespace DisjointBlocks

variable {l : ℕ} {Y : Fin l → Set ι}

theorem eq_of_mem (h : DisjointBlocks Y) (a a' : Fin l) (i : ι) (hi : i ∈ Y a) (hi' : i ∈ Y a') : a = a' :=
  h.2.eq (Set.not_disjoint_iff.2 ⟨i, hi, hi'⟩)

theorem one_le_ncard [Fintype ι] (h : DisjointBlocks Y) (a : Fin l) : (1 : ℝ) ≤ (Y a).ncard := by
  exact_mod_cast (Set.ncard_pos (Set.toFinite _)).2 (h.1 a)

/-- If each block contributes at most `c` for each of its variables, then all of them contribute at most `n c`. -/
theorem sum_le [Fintype ι] (h : DisjointBlocks Y) {s : Fin l → ℝ} {c : ℝ} (c0 : 0 ≤ c)
    (each : ∀ a, s a ≤ (Y a).ncard * c) : ∑ a, s a ≤ Fintype.card ι * c := by
  have total : ∑ a, (Y a).ncard ≤ Fintype.card ι := by
    simpa [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) h.2, finsum_eq_sum_of_fintype]
      using Set.ncard_le_card (⋃ a, Y a)
  refine (sum_le_sum fun a _ => each a).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast total) c0

end DisjointBlocks

end Nechiporuk
