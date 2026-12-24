import Nechiporuk.Ceiling.Dimensions
import Nechiporuk.Basic.Rates

/-!
# What one block can contribute, for a function of bits

From each accepted input we learn at most as many bits as the block has, and a subfunction holds at most `n` bits.
-/

noncomputable section

namespace Nechiporuk

open Finset Real Submodule

variable {ι α K : Type} [Fintype ι] [Field K] {r : ℕ}

/-- Three limits on the number `β` of bits that `r` inputs to the block `Y` can reveal about a subfunction of `P`. The last
matters only for short blocks. -/
structure Limits (P : (ι → Bool) → α) (Y : Set ι) (r : ℕ) (β : ℝ) : Prop where
  rows : β ≤ logb 2 (subfunctionCount P Y)
  columns : β ≤ Y.ncard * r
  short : β / √r ≤ 4 * Y.ncard * √(2 ^ Y.ncard)

private theorem div_sqrt_le {β ℓ L : ℝ} (hr : 1 ≤ r) (rows : β ≤ L) (columns : β ≤ ℓ * r) : β / √r ≤ √(ℓ * L) := by
  have r0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rw [div_le_iff₀ (sqrt_pos.2 r0), ← sqrt_mul' _ r0.le]
  obtain neg | pos := le_total β 0
  exacts [neg.trans (sqrt_nonneg _), le_sqrt_of_sq_le (by nlinarith)]

/-- The rank of M_r obeys the limits. -/
theorem limits_rank [DecidableEq ι] (P : (ι → Bool) → K) {Y : Set ι} (hY : (1 : ℝ) ≤ Y.ncard) (hr : 1 ≤ r) :
    Limits P Y r (logb 2 (productMatrix P Y r).rank) := by
  classical
  have columns : logb 2 (productMatrix P Y r).rank = productBits K (fun y ρ => P (combine Y ρ y)) r := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact congrArg (fun v : (Fin r → ι → Bool) → (ι → Bool) → K => logb 2 (Module.finrank K (span K (Set.range v))))
      (funext fun y => (Finset.prod_fn univ fun j ρ => P (combine Y ρ (y j))).symm)
  have card : Fintype.card (Y → Bool) = 2 ^ Y.ncard := by simp [← Nat.card_coe_set_eq]
  have spanned (y) :
      (fun ρ => P (combine Y ρ y)) ∈ span K (Set.range fun (y : Y → Bool) ρ => P (combine Y ρ (extendBlock y))) :=
    subset_span ⟨fun i => y i, by simp only [combine_extendBlock]⟩
  refine ⟨logb_natCast_le_logb_natCast one_le_two ?_, columns ▸ productBits_le_mul card spanned,
    columns ▸ (productBits_le_sqrt card hr spanned).trans (by gcongr; linarith)⟩
  have finite := Set.finite_range fun ρ y => P (combine Y ρ y)
  rw [Matrix.rank_eq_finrank_span_row, subfunctionCount, Set.ncard_eq_toFinset_card _ finite]
  refine (finrank_le_of_le_span (span_mono (Set.range_subset_iff.2 fun ρ => ?_))).2.trans
    (card_image_le (f := fun g (y : Fin r → ι → Bool) => ∏ j, g (y j)))
  exact mem_image.2 ⟨_, finite.mem_toFinset.2 ⟨ρ, rfl⟩, rfl⟩

omit [Fintype ι] in
theorem hasCover_of_family {f : BooleanFunction ι} {Y : Set ι} {I : Type} [Finite I] (rows : I → Set (ι → Bool))
    (columns : I → Set (Fin r → ι → Bool)) (h : ∀ ρ y, (∀ j, f (combine Y ρ (y j))) ↔ ∃ i, ρ ∈ rows i ∧ y ∈ columns i) :
    HasCover f Y r (Nat.card I) :=
  have e := (Finite.equivFin I).symm
  ⟨rows ∘ e, columns ∘ e, fun ρ y => (h ρ y).trans e.surjective.exists⟩

/-- So does its cover number, since each distinct row, or column, gives a rectangle. -/
theorem limits_cover (f : BooleanFunction ι) {Y : Set ι} (hY : (1 : ℝ) ≤ Y.ncard) (hr : 1 ≤ r) :
    Limits f Y r (logb 2 (coverNumber f Y r)) := by
  classical
  have rows : logb 2 (coverNumber f Y r) ≤ logb 2 (subfunctionCount f Y) := by
    refine logb_natCast_le_logb_natCast one_le_two (Nat.sInf_le ?_)
    rw [subfunctionCount, ← Nat.card_coe_set_eq]
    refine hasCover_of_family (fun g => {ρ | ∀ y, g.1 y → f (combine Y ρ y)}) (fun g => {y | ∀ j, g.1 (y j)}) fun ρ y => ?_
    exact ⟨fun h => ⟨⟨_, ρ, rfl⟩, fun _ => id, h⟩, fun ⟨g, row, column⟩ j => row _ (column j)⟩
  have columns : logb 2 (coverNumber f Y r) ≤ Y.ncard * r := by
    have cover : HasCover f Y r (Nat.card (Fin r → Y → Bool)) :=
      hasCover_of_family (fun z => {ρ | ∀ j, f (combine Y ρ (extendBlock (z j)))}) (fun z => {y | z = fun j i => y j i.1})
        (by simp [combine_extendBlock])
    exact_mod_cast logb_le_of_le_two_pow (c := coverNumber f Y r) (n := Y.ncard * r)
      ((Nat.sInf_le cover).trans (by simp [← Nat.card_coe_set_eq, pow_mul]))
  refine ⟨rows, columns, (div_sqrt_le hr (rows.trans (logb_subfunctionCount_le_two_pow f Y)) columns).trans ?_⟩
  rw [sqrt_mul (by linarith)]
  exact mul_le_mul_of_nonneg_right (sqrt_le_iff.2 ⟨by linarith, by nlinarith only [hY]⟩) (sqrt_nonneg _)

variable {P : (ι → Bool) → α}

section OneBlock

variable {Y : Set ι} {β : ℝ}

/-- A long block of `ℓ` variables contributes at most √(ℓ n), and a short one O(ℓ n^(1/4)). -/
theorem Limits.le_improved (limits : Limits P Y r β) (two : (2 : ℝ) ≤ Fintype.card ι) (hr : 1 ≤ r) :
    β / √r ≤ Y.ncard * (8 * √(Fintype.card ι) / √(logb 2 (Fintype.card ι))) := by
  have n0 : (0 : ℝ) < Fintype.card ι := by linarith
  have log0 : 0 < √(logb 2 (Fintype.card ι)) := sqrt_pos.2 (logb_pos one_lt_two (by linarith))
  have outside := div_sqrt_le hr (limits.rows.trans (logb_subfunctionCount_le_card P _)) limits.columns
  have inside := limits.short
  generalize (Fintype.card ι : ℝ) = n at *
  generalize Y.ncard = ℓ at *
  rw [← mul_div_assoc, le_div_iff₀ log0]
  obtain long | short := long_or_short n0 ℓ
  · calc _ ≤ √(ℓ * n) * √(2 * ℓ) := by gcongr
      _ ≤ _ := by
        rw [← sqrt_mul (by positivity)]
        exact sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, mul_pow, sq_sqrt n0.le]; nlinarith only [n0, sq_nonneg (ℓ : ℝ)]⟩
  · have root : 1 ≤ n ^ (1 / 4 : ℝ) := one_le_rpow (by linarith) (by norm_num)
    have logarithm : √(logb 2 n) ≤ 2 * n ^ (1 / 4 : ℝ) :=
      sqrt_le_iff.2 ⟨by positivity, by nlinarith only [root, logb_le_fourthRoot n0]⟩
    calc _ ≤ 4 * ℓ * n ^ (1 / 4 : ℝ) * (2 * n ^ (1 / 4 : ℝ)) :=
          mul_le_mul (inside.trans (by gcongr)) logarithm log0.le (by positivity)
      _ = _ := by rw [← fourthRoot_sq n0.le]; ring

theorem Limits.le_nechiporuk (limits : Limits P Y r β) (hr : 1 ≤ r) :
    β / √r ≤ (Fintype.card ι : ℝ) ^ (1 / 4 : ℝ) / 2 * (Y.ncard + √(logb 2 (subfunctionCount P Y))) := by
  have q0 := rpow_nonneg (Fintype.card ι).cast_nonneg (1 / 4)
  have square := fourthRoot_sq (Fintype.card ι).cast_nonneg
  generalize (Fintype.card ι : ℝ) ^ (1 / 4 : ℝ) = q at *
  refine (div_sqrt_le hr (limits.rows.trans (sq_sqrt (logb_two_natCast_nonneg _)).ge) limits.columns).trans ?_
  have small := square ▸ sqrt_le_sqrt (logb_subfunctionCount_le_card P Y)
  have L0 := sqrt_nonneg (logb 2 (subfunctionCount P Y))
  generalize √(logb 2 (subfunctionCount P Y)) = L at *
  generalize Y.ncard = ℓ
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  linarith [mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ ℓ * L), sq_nonneg (q * (ℓ - L))]

end OneBlock

variable {l : ℕ} {Y : Fin l → Set ι} {r : Fin l → ℕ} {β : Fin l → ℝ}

/-- **Part (a).** -/
theorem sum_le_improvedRate (two : (2 : ℝ) ≤ Fintype.card ι) (blocks : DisjointBlocks Y) (hr : ∀ i, 1 ≤ r i)
    (limits : ∀ i, Limits P (Y i) (r i) (β i)) : ∑ i, β i / √(r i) ≤ 8 * improvedRate (Fintype.card ι) :=
  (blocks.sum_le (by positivity) fun i => (limits i).le_improved two (hr i)).trans_eq
    (by rw [improvedRate, rpow_three_halves (Nat.cast_nonneg _)]; ring)

/-- **Part (b).** -/
theorem sum_le_nechiporuk (blocks : DisjointBlocks Y) (hr : ∀ i, 1 ≤ r i) (limits : ∀ i, Limits P (Y i) (r i) (β i)) :
    ∑ i, β i / √(r i) ≤
      (Fintype.card ι : ℝ) ^ (1 / 4 : ℝ) / 2 * (Fintype.card ι + ∑ i, √(logb 2 (subfunctionCount P (Y i)))) := by
  rw [mul_add, ← sub_le_iff_le_add, mul_sum, ← sum_sub_distrib, mul_comm]
  exact blocks.sum_le (by positivity) fun i => by linarith [(limits i).le_nechiporuk (hr i)]

end Nechiporuk
