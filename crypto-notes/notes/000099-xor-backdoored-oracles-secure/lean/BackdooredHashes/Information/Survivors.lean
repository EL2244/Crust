import Shared.Probability.Basic

/-!
# The positions that survive the erasures

To see `x̂_U` is to see a random subset `A` of `U`, independent of the table, and the bits `x_A`. So an entropy or a
divergence that involves `x̂_U` is an average over `A`.
-/

noncomputable section
namespace BackdooredHashes
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {η : ℝ} {U U' A : Finset I} {i : I}

/-- The positions of `U` that survive the erasures. -/
def survivors (η : ℝ) (U : Finset I) : Law (Finset I) := ((coin η).iid I).map fun erased => U.filter (!erased ·)

omit [DecidableEq I] in
theorem subset_of_mem_survivors (h : A ∈ (survivors η U).support) : A ⊆ U := by
  obtain ⟨erased, -, rfl⟩ := Law.mem_support_map.1 h
  exact filter_subset _ _

omit [DecidableEq I] in
/-- A larger set has more survivors. -/
theorem ex_survivors_mono (η : ℝ) (h : U' ⊆ U) {φ : Finset I → ℝ} (mono : ∀ A B, A ⊆ B → φ A ≤ φ B) :
    (survivors η U').ex φ ≤ (survivors η U).ex φ :=
  ((coin η).iid I).ex_mono fun _ => mono _ _ (filter_subset_filter _ h)

/-- Position `i` is erased with probability `η`, independently of the others. -/
theorem ex_survivors (h0 : 0 ≤ η) (h1 : η ≤ 1) (hi : i ∈ U) (φ : Finset I → ℝ) :
    (survivors η U).ex φ =
      η * (survivors η (U.erase i)).ex φ + (1 - η) * (survivors η (U.erase i)).ex fun A => φ (insert i A) := by
  simp only [survivors, Law.ex_map, ← Law.ex_const_mul, ← Law.ex_add]
  rw [Law.ex_pi_update _ i]
  refine Law.ex_congr _ fun erased => ?_
  rw [ex_coin h0 h1]
  congr 3 <;> ext k <;> by_cases hk : k = i <;> simp [hk, hi]

end BackdooredHashes
