import Froberg.TwoConstructions.ModuleToMap
import Froberg.TwoConstructions.MapToModule
/-!
# A defect that shrinks (Section 9.1)

One construction leads from modules to maps, and multiplies the defect by N / (N + D) < 1. The other leads back with no
increase. So the least defect is zero. For 20 quadrics in 14 variables this is the inequality β ≤ (420/425) β of
Section 3.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]

/-- **Going once around.** Let each βₗ vanish at the `ν l j` in the lower degrees, and let σₗ be their sum. If the block
lengths Nₗ satisfy εσₗ ≤ dₗ / Nₗ for the ratio ε = n / (N + D), then every βₗ vanishes at 1 + dₗ / Nₗ. -/
theorem two_constructions [Infinite F] {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (S : Finset Λ) (d : Λ → ℕ) (D : ℕ)
    (N : Λ → ℚ) (ν : Λ → ℕ → ℝ) (hd : ∀ l ∈ S, 1 ≤ d l) (hD : ∀ l ∈ S, d l ≤ D) (hN : ∀ l ∈ S, 0 < N l)
    (hν : ∀ l ∈ S, ∀ j < d l, 0 ≤ ν l j) (hβ : ∀ l ∈ S, ∀ j < d l, beta F n (S.erase l) d (D - d l + j) j (ν l j) = 0)
    (fits : ∀ l ∈ S, n / (∑ l ∈ S, (N l : ℝ) + D) * ∑ j ∈ Finset.range (d l), ν l j ≤ d l / N l) :
    ∀ l ∈ S, beta F n (S.erase l) d D (d l) (1 + d l / N l) = 0 := by
  intro l hl
  let β (l : Λ) := beta F n (S.erase l) d D (d l) (1 + d l / N l)
  -- It suffices to treat the largest of these values.
  obtain ⟨i, hi, largest⟩ := S.exists_max_image β ⟨l, hl⟩
  refine le_antisymm ((largest l hl).trans (le_of_forall_pos_le_add fun δ hδ => ?_)) (beta_nonneg _ _ _ _ _)
  have one_le : 1 ≤ D := (hd i hi).trans (hD i hi)
  have total : 0 ≤ ∑ l ∈ S, (N l : ℝ) := Finset.sum_nonneg fun l hl => by exact_mod_cast (hN l hl).le
  obtain ⟨P, ratio, there⟩ := module_to_map (F := F) (n := n) S d N D one_le hD hN i hδ
  have back : β i ≤ P.kappa S d D := by
    have := map_to_module P S d (D - d i) (hd i hi) (ν i) (hν i hi) (hβ i hi)
    rw [Nat.sub_add_cancel (hD i hi)] at this
    refine (beta_antitone _ _ _ _ ?_ (add_le_add le_rfl (ratio ▸ fits i hi))).trans this
    exact add_nonneg zero_le_one
      (mul_nonneg P.ratio_nonneg (Finset.sum_nonneg fun j hj => hν i hi j (Finset.mem_range.1 hj)))
  have shrinks := calc
    (∑ l ∈ S, (N l : ℝ) + D) * β i ≤ (∑ l ∈ S, (N l : ℝ) + D) * P.kappa S d D := by gcongr
    _ ≤ ∑ l ∈ S, N l * β l + δ := there
    _ ≤ (∑ l ∈ S, (N l : ℝ)) * β i + δ := by
      rw [Finset.sum_mul]
      gcongr with l hl
      exacts [mod_cast (hN l hl).le, largest l hl]
  have : β i ≤ D * β i := le_mul_of_one_le_left (beta_nonneg _ _ _ _ _) (by exact_mod_cast one_le)
  linarith

end Froberg.Dual
