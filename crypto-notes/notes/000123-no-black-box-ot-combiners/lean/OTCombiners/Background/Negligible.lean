import OTCombiners.Definitions.Protocols
import Shared.Cryptography.Asymptotics
import Shared.Probability.Basic
/-! # Functions that are not negligible -/
namespace OTCombiners
open Cryptography Filter

variable {ι : Type} {f g : ℕ → ℝ}

/-- **The wording of Section 4:** `f` is at least an inverse polynomial for infinitely many `κ`. -/
theorem nonNegligible_iff : NonNegligible f ↔ ∃ c : ℕ, ∃ᶠ κ : ℕ in atTop, 1 / (κ : ℝ) ^ c ≤ f κ := by
  simp only [NonNegligible, negligible_def, abs_of_nonneg (le_max_right (f _) 0), not_forall, not_eventually, not_le]
  refine ⟨fun ⟨c, h⟩ => ⟨c, h.mono fun κ large => ?_⟩,
    fun ⟨c, h⟩ => ⟨c + 1, (h.and_eventually (eventually_gt_atTop 1)).mono fun κ ⟨large, two⟩ => ?_⟩⟩
  · exact ((lt_max_iff.1 large).resolve_right (not_lt.2 (by positivity))).le
  · exact lt_max_of_lt_left ((one_div_pow_lt_one_div_pow_of_lt (Nat.one_lt_cast.2 two) c.lt_succ_self).trans_le large)

namespace NonNegligible

theorem of_frequently {δ : ℝ} (pos : 0 < δ) (h : ∃ᶠ κ in atTop, δ ≤ f κ) : NonNegligible f :=
  nonNegligible_iff.2 ⟨1, (h.and_eventually (tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const pos)).mono
    fun κ ⟨large, small⟩ => by simpa only [pow_one] using small.trans large⟩

theorem of_le (h : NonNegligible f) (le : ∀ κ, 0 < f κ → f κ ≤ g κ) : NonNegligible g :=
  fun small => h (small.of_le (.of_forall fun κ => by grind))

theorem not_zero : ¬ NonNegligible fun _ => 0 := by simpa [NonNegligible] using Negligible.zero

/-! If a finite sum is not negligible, then one of its terms is not. -/

theorem of_add (h : NonNegligible fun κ => f κ + g κ) : NonNegligible f ∨ NonNegligible g :=
  not_and_or.1 fun ⟨hf, hg⟩ => h ((hf.add hg).of_le (.of_forall fun κ => by grind))

theorem of_sum {f : ι → ℕ → ℝ} {T : Finset ι} (h : NonNegligible fun κ => ∑ i ∈ T, f i κ) :
    ∃ i, NonNegligible (f i) := by
  induction T using Finset.cons_induction with
  | empty => exact (not_zero h).elim
  | cons i T _ ih =>
    simp only [Finset.sum_cons] at h
    exact h.of_add.elim (⟨i, ·⟩) ih

theorem of_ex {f : ι → ℕ → ℝ} {μ : Law ι} (h : NonNegligible fun κ => μ.ex (f · κ)) : ∃ i, NonNegligible (f i) := by
  simp only [Law.ex_eq_sum_support] at h
  obtain ⟨i, h⟩ := h.of_sum
  exact ⟨i, h.of_le fun κ pos =>
    mul_le_of_le_one_left (pos_of_mul_pos_right pos (μ.mass_nonneg i)).le (μ.mass_le_one i)⟩

end NonNegligible
end OTCombiners
