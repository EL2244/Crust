import Superlinear.Predictors.ExactParity
import Shared.LinearAlgebra.GrowthTactic

/-! # Sorting is hard (Theorem 1.2)

Sorting the words `Z` by the permuted labels gives `π⁻¹Z`, and ⟨πY, Z⟩ = ⟨Y, π⁻¹Z⟩. So sorting gives away the parity,
and every such task is hard (`Predictors/ExactParity.lean`). -/

noncomputable section
namespace Superlinear
open Complexity Filter Matrix

/-- The inner product of two lists of words takes at most three gates for each bit. -/
theorem hasCirc_sum_dotProduct {α : Type} [Bits α] {w : ℕ} (hw : 0 < w) {Y Z : α → Word w → Word w} (hY : IsProj Y)
    (hZ : IsProj Z) : HasCirc (fun x => ∑ j, Y x j ⬝ᵥ Z x j) (3 * (w * 2 ^ w)) := by
  have entry {X : α → Word w → Word w} (h : IsProj X) (j b) : HasCirc (fun x => X x j b) 0 :=
    IsProj.hasCirc (by fun_prop)
  refine (HasCirc.sum Finset.univ fun j _ => HasCirc.sum Finset.univ fun b _ =>
    (entry hY j b).mul (entry hZ j b)).mono ?_
  simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, len_F2]
  calc 2 ^ w * (w * (0 + 0 + 1 + 1) + 1)
    _ ≤ 2 ^ w * (3 * w) := Nat.mul_le_mul_left _ (by omega)
    _ = 3 * (w * 2 ^ w) := by ring

set_option synthInstance.maxSize 512 in
/-- Sorting gives away the parity for one list. -/
theorem sorts_givesParity {w : ℕ} (hw : 0 < w) : GivesParity (Sorts w) 1 w 5 := by
  refine ⟨fun x => (dropPadding x.1 0, x.2.2 0), fun x => ∑ j, x.1.2.1 0 j ⬝ᵥ x.2 j, 3 * (w * 2 ^ w), by fun_prop,
    hasCirc_sum_dotProduct hw (by fun_prop) (by fun_prop), ?_, ?_⟩
  · simp only [len_prod, len_fun, len_F2, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact le_of_eq (by ring)
  · intro π Y Z sorted right
    simp only [Sorts, dropPadding_permute] at right
    calc ∑ j, Y 0 j ⬝ᵥ sorted j
      _ = ∑ j, Y 0 ((π 0).symm j) ⬝ᵥ sorted ((π 0).symm j) :=
        (Equiv.sum_comp (π 0).symm fun j => Y 0 j ⬝ᵥ sorted j).symm
      _ = permutedParity π Y Z := by simp only [right (π 0).symm.injective, permutedParity, permute, Fin.sum_univ_one]

/-- Sorting is hard at the very word lengths at which guessing is. -/
theorem NoPredictor.sorting {k w κ : ℕ} {ε : ℝ} (hard : NoPredictor (max k 3) 1 w κ ε) (weak : ε ≤ 1 / 3) (hw : 0 < w) :
    NeedsMoreThan k (Sorts w) ((κ - 9) * (w * 2 ^ w)) :=
  (hard.needsMoreThan weak (sorts_givesParity hw)).mono (le_of_eq (by push_cast; ring))

/-- **Theorem 1.2** follows from the bound for guessing, with half its exponent. -/
theorem GuessingIsHard.sorting (hard : GuessingIsHard) : SortingIsHard := by
  obtain ⟨δ, hδ, hard⟩ := hard.exact_parity
  refine ⟨δ / 2, by linarith, fun k => frequently_atTop.2 fun w₀ => ?_⟩
  have large : ∀ᶠ p : ℕ in atTop, (w₀ : ℝ) ≤ (p : ℝ) ^ δ ∧ (p : ℝ) ^ (δ / 2) + 9 ≤ (p : ℝ) ^ δ := by growth
  obtain ⟨p, ⟨w, power, le_w, w_le, hard⟩, w₀_le, room⟩ := ((hard k).and large).exists
  have hw : 0 < w := Nat.pos_of_isPowerOfTwo power
  refine ⟨w, by exact_mod_cast w₀_le.trans le_w, (hard ⟨0, rfl⟩ (sorts_givesParity hw)).mono ?_⟩
  have root_le : (w : ℝ) ^ (δ / 2) ≤ (p : ℝ) ^ (δ / 2) := by gcongr
  calc (w : ℝ) ^ (1 + δ / 2) * 2 ^ w
    _ = (w : ℝ) ^ (δ / 2) * (1 * w * 2 ^ w : ℕ) := by
      rw [Real.rpow_add (by exact_mod_cast hw), Real.rpow_one]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg _)

end Superlinear
