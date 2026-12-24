import Vrf.Math.TableGauss.Witness.Controls
/-! # The table sampler: pins -/
noncomputable section
namespace Vrf.TableGauss.Witness
open Common Common.Gauss Real Finset
open scoped ENNReal

/-- The value read from an even word is at least `i` exactly when the word's upper part is below entry `i`. -/
theorem read_size {B : ℕ} {ν : ℝ} (hB : 1 ≤ B) (hν : 0 < ν) (v : ℕ) {i : ℕ} (hi : 1 ≤ i) : (i : ℤ) ≤ read B ν (2 * v) ↔ v < entry B ν i := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * log 2 * B * ν + 1)
  have p : 0 ≤ 2 * log 2 * B * ν := by have := log_pos one_lt_two; positivity
  rw [← le_count (entry_anti B ν) (entry_zero hν B n hB (by nlinarith)) v hi]
  simp [read, count]
/-- At variance parameter 1 and words of one byte, the first entries are 128 and 76. -/
theorem entry_value : entry 8 1 0 = 128 ∧ entry 8 1 1 = 76 := by
  constructor
  · rw [entry, show {y : ℤ | ((0 : ℕ) : ℤ) ≤ |y|} = Set.univ from Set.eq_univ_of_forall fun y => abs_nonneg y,
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)]
    norm_num
  have e : {y : ℤ | ((1 : ℕ) : ℤ) ≤ |y|} = {0}ᶜ := Set.ext fun y => by
    simp only [Set.mem_setOf_eq, Set.mem_compl_singleton_iff, ← abs_pos]; omega
  have t := (total 1 le_rfl).1 0
  have r := ripple_le (ν := 1) (k := 20) zero_le_one (by norm_num)
  have r0 := ripple_pos 1
  have s1 : 2.5 ≤ √(2 * π * 1) := le_sqrt_of_sq_le (by linarith [pi_gt_d2])
  have s2 : √(2 * π * 1) ≤ 2.507 := sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d4]⟩
  rw [show ∑' y : ℤ, exp (-((y : ℝ) - 0) ^ 2 / (2 * 1)) = theta 1 0 by simp [theta, rho], abs_le] at t
  have a : 2.47 ≤ theta 1 0 := by nlinarith
  have b : theta 1 0 ≤ 2.508 := by nlinarith
  rw [entry, e, toReal_event_compl, PMF.toOuterMeasure_apply_singleton, sqrt_one, gauss_apply_real one_ne_zero,
    show rho 1 (((0 : ℤ) : ℝ) - 0) = 1 by simp [rho], Nat.floor_eq_iff' (by norm_num)]
  have c := one_div_le_one_div_of_le (by norm_num) a
  have d := one_div_le_one_div_of_le (by linarith) b
  norm_num at c d ⊢
  constructor <;> linarith
/-- Each coefficient of a drawn state comes from a table. -/
theorem drawn_pin (w : Widths) (C Z M₁ M₂ : Type) [Fintype C] [Fintype Z] [Fintype M₁] [Fintype M₂] (y) :
    drawn w C Z M₁ M₂ y = (∏ i, (table w.B (w.ν / w.κ / 4)).map (2 * ·) (y.1 i)) * ((∏ i, table w.B w.ν (y.2.1 i)) *
      ((∏ i, mask (table w.B w.ν) w.l₁ (y.2.2.1 i)) * ∏ i, mask (table w.B w.ν) w.l₂ (y.2.2.2 i))) := parts_apply ..
/-- At category 1 a drawn state does not have the exact law. -/
theorem not_within : ¬ Within one 128 768 7168 11520 0 := fun h => by
  have e := statDist_eq_zero.1 (le_antisymm (h (Fin 128) (Fin 768) (Fin 7168) (Fin 11520) (by simp) (by simp) (by simp) (by simp))
    (statDist_nonneg _ _))
  obtain ⟨x, hx⟩ : ∃ x, x ∉ (table one.B one.ν).support := by
    rw [table, PMF.support_map]; exact ((Set.toFinite _).image _).exists_notMem
  obtain ⟨K, K0, k⟩ := byWeight one (Fin 128) (Fin 768) (Fin 7168) (Fin 11520) (by norm_num [one]) (by norm_num [one])
  have := k (0, fun _ => x, 0, 0)
  rw [← e, drawn_pin, prod_eq_zero (mem_univ (0 : Fin 768)) (by simpa using hx), zero_mul, mul_zero, if_pos (by simp)] at this
  exact (ENNReal.ofReal_pos.2 (div_pos (exp_pos _) K0)).ne this
end Vrf.TableGauss.Witness
