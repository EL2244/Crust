import DecodingToLWE.BinaryProblems.LPN
import DecodingToLWE.BinaryProblems.Lists
import DecodingToLWE.Translation.Assumptions
import DecodingToLWE.Translation.Stages

/-! # Proposition 8.2, against programs

If decoding `t` errors is hard, then LPN is hard at the noise rate 2 t² / k, and sparse subset sum modulo 2 is hard with 2 t²
lists. So fewer errors than any power of the length give All-Rates-LPN and Binary-Lists. -/

noncomputable section
namespace DecodingToLWE
open Classical Filter
variable [Subroutines]

/-! ## Fewer errors than any power of the length -/

/-- The number of errors can be taken so small that 2 t² is below `n ^ (1 / e)`. -/
theorem FewErrorsForPrograms.below (h : FewErrorsForPrograms) (e a : ℕ) : ∀ᶠ n in atTop, ∃ t, 1 < t ∧ 8 * t ^ 3 < n ∧
    (∀ w, n ≤ w ^ e + 1 → 2 * t ^ 2 ≤ w) ∧ ProgramHard (decoding n t).adv (n ^ a) := by
  filter_upwards [h (3 * e + 7) a] with n ⟨t, two, few, hard⟩
  have cube : 8 * t ^ 3 + 1 ≤ n := le_trans (by poly) few
  have root : (2 * t ^ 2) ^ e + 2 ≤ n := le_trans (by poly) few
  exact ⟨t, two, cube, fun w hw => le_of_not_gt fun lt => by have := Nat.pow_le_pow_left lt.le e; omega, hard⟩

theorem FewErrorsForPrograms.allRatesLPN (h : FewErrorsForPrograms) : AllRatesLPNForPrograms := fun e a => by
  obtain ⟨n₀, few⟩ := eventually_atTop.1 (h.below e ((a + 2) * 20001))
  refine ⟨n₀ + 1, fun k large τ m lo hi hm => ?_⟩
  obtain ⟨t, errors, cube, small, hard⟩ := few (k + 1) (by omega)
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have le : k ^ a ≤ (k + 1) ^ (a + 2) := (Nat.pow_le_pow_left k.le_succ a).trans (Nat.pow_le_pow_right k.succ_pos (by omega))
  have square : t ^ 2 * 2 ≤ t ^ 3 := Nat.mul_le_mul_left _ errors
  rw [pow_mul] at hard
  refine (lpn_of_decoding hard (by omega) (by poly) (hm.trans le) ?_ ?_).mono (Nat.pow_pos (by omega)) le
  · exact div_le_div_of_nonneg_right (by exact_mod_cast small τ (by omega)) pos.le
  · rw [div_le_div_iff₀ pos (by norm_num), one_mul, mul_comm]; exact_mod_cast hi

theorem FewErrorsForPrograms.binaryLists (h : FewErrorsForPrograms) : BinaryListsForPrograms := fun e a => by
  refine eventually_atTop.1 ?_
  filter_upwards [h.below e (a * 10001)] with u ⟨t, errors, cube, small, hard⟩ w b _ many
  rw [pow_mul] at hard
  exact lists_of_decoding hard errors cube.le (small w (by omega))

/-! ## Polylogarithmically many errors -/

namespace PolylogDecodingForPrograms
variable {κ μ D : ℕ} (h : PolylogDecodingForPrograms κ μ D) (D0 : 0 < D) (gap : D < μ)
include h D0 gap

/-- Since μ / D > 1, the hardness is superpolynomial. -/
theorem hard (e a : ℕ) :
    ∀ᶠ n in atTop, ∃ t, t ≤ Nat.log 2 n ^ κ ∧ 1 < t ∧ t ^ e ≤ n ∧ ProgramHard (decoding n t).adv (n ^ a) := by
  filter_upwards [h, Large.lg ((Large.const_mul_pow ((2 * a) ^ D) D).and (eventually_ge_atTop 1)),
    Large.lg_pow_le 1 (κ * e), eventually_ge_atTop 1] with n ⟨t, two, few, hard⟩ ⟨big, log⟩ small pos
  have le := (Nat.le_self_pow D0.ne' t).trans few
  rw [one_mul, pow_mul] at small
  rw [← mul_pow] at big
  refine ⟨t, le, two, (Nat.pow_le_pow_left le e).trans small, (hard ((Nat.log 2 n + 1) * a) ?_).mono (Nat.pow_pos pos) ?_⟩
  · exact (Nat.pow_le_pow_left (by linarith [Nat.mul_le_mul_left a log]) D).trans (big.trans (Nat.pow_le_pow_right log gap))
  · exact (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le a).trans (pow_mul ..).ge

theorem fewErrors : FewErrorsForPrograms := fun e a => (h.hard D0 gap e a).mono fun _ ⟨t, _, rest⟩ => ⟨t, rest⟩

/-- Polylogarithmically many lists are then enough. So the pads have few summands. -/
theorem lists (a : ℕ) : ∀ᶠ u : ℕ in atTop, ∀ (w b : ℕ) [NeZero b], 2 * (Nat.log 2 u ^ κ) ^ 2 ≤ w → u ≤ b → w * b ≤ u ^ a →
    ProgramHard (subsetSumIn (Fin u → ZMod 2) (Fin w) (ZMod b)).adv (u ^ a) := by
  filter_upwards [h.hard D0 gap 6 (a * 10001)] with u ⟨t, le, errors, few, hard⟩ w b _ many
  rw [pow_mul] at hard
  exact lists_of_decoding hard errors (le_trans (by poly) few) ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left le 2)).trans many)

end PolylogDecodingForPrograms
end DecodingToLWE
