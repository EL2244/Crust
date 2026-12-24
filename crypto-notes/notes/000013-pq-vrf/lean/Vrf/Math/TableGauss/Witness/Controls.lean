import Vrf.Math.TableGauss.Proof.State
/-! # The table sampler: controls

The sampler is never exact, its table is not empty, and without the sign bit it is far from the Gaussian. -/
noncomputable section
namespace Vrf.TableGauss.Witness
open Common Common.Gauss Real
open scoped ENNReal

instance : Nonempty Widths := ⟨one⟩

/-- The premises of `Precision` hold together, at the length used for category 1. -/
theorem premises : 1 ≤ 128 ∧ (0 : ℝ) < 1450 ∧ entry 128 1450 (507 + 1) = 0 :=
  ⟨by norm_num, by norm_num, entry_zero_num (by norm_num) _ _ (by norm_num) (by norm_num)⟩

/-- The distance is never zero: the sampler takes finitely many values. -/
theorem inexact (B : ℕ) {ν : ℝ} (hν : 0 < ν) : statDist (table B ν) (gauss √ν) ≠ 0 := fun h => by
  have e := congrArg PMF.support (statDist_eq_zero.1 h)
  have u : (gauss √ν).support = Set.univ := Set.eq_univ_of_forall (mem_support_gauss (by positivity) 0)
  rw [u, table, PMF.support_map] at e
  exact Set.infinite_univ (e ▸ (Set.toFinite _).image _)

theorem centre_le : (gauss √1450 0 0).toReal ≤ 1 / 30 := by
  have s : (30 : ℝ) ≤ √1450 := le_sqrt_of_sq_le (by norm_num)
  have p : (1 : ℝ) ≤ √(2 * π) := one_le_sqrt.2 (by linarith [pi_gt_three])
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (((masses _ (by linarith)).1 0).trans (ENNReal.ofReal_le_ofReal ?_))
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

/-- The table of category 1 has a nonzero entry. -/
theorem nonzero : entry 128 1450 1 ≠ 0 := fun h => by
  have d := precision 128 0 1450 (by norm_num) (by norm_num) h
  have t : table 128 1450 0 = 1 := by
    rw [← mean_ind_eq, table, mean_map, mean_congr _ (g' := fun _ => 1) fun u _ => ind_pos ?_, mean_const]
    have : {i | 1 ≤ i ∧ u.val / 2 < entry 128 1450 i} = ∅ := Set.eq_empty_of_forall_notMem fun i hi => by
      have := entry_anti 128 1450 hi.1
      have := hi.2
      omega
    rw [read, this]; simp
  have a := (le_abs_self _).trans (abs_apply_sub_le (table 128 1450) (gauss √1450) 0)
  rw [t, ENNReal.toReal_one] at a
  have := centre_le
  norm_num at d
  linarith

/-- A sampler that drops the sign is at distance at least 0.48. -/
theorem unsigned : 0.48 ≤ statDist ((table 128 1450).map (|·|)) (gauss √1450) := by
  have hs : √1450 ≠ 0 := by positivity
  have a := (neg_le_abs _).trans (abs_event_sub_le ((table 128 1450).map (|·|)) (gauss √1450) {y | y < 0})
  have z : ((table 128 1450).map (|·|)).toOuterMeasure {y | y < 0} = 0 := by
    rw [← mean_ind, mean_map]; exact (mean_ind_eq_zero _ _).2 fun a _ => not_lt.2 (abs_nonneg a)
  have n : mean (gauss √1450) (fun y => ind (0 < y)) = mean (gauss √1450) fun y => ind (y < 0) := by
    conv_rhs => rw [← neg_zero (G := ℝ), ← gauss_map_neg hs, mean_map]
    exact mean_congr _ fun y _ => ind_congr (by omega)
  have s : mean (gauss √1450) (fun y => ind (y < 0)) + mean (gauss √1450) (fun y => ind (0 < y)) + gauss √1450 0 0 = 1 := by
    rw [← mean_ind_eq, ← mean_add, ← mean_add, mean_congr _ (g' := fun _ => 1) fun y _ => ?_, mean_const]
    rcases lt_trichotomy y 0 with h | h | h
    · rw [ind_pos h, ind_neg (by omega), ind_neg (by omega)]; simp
    · rw [ind_neg (by omega), ind_neg (by omega), ind_pos h]; simp
    · rw [ind_neg (by omega), ind_pos h, ind_neg (by omega)]; simp
  have s' := congrArg ENNReal.toReal s
  rw [n, mean_ind, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨event_ne_top _ _, event_ne_top _ _⟩) (PMF.apply_ne_top _ _),
    ENNReal.toReal_add (event_ne_top _ _) (event_ne_top _ _), ENNReal.toReal_one] at s'
  rw [z, ENNReal.toReal_zero] at a
  linarith [centre_le]

/-- The sign comes from the low bit of the word and the size from the rest. -/
theorem read_pin (B : ℕ) (ν : ℝ) (v : ℕ) : read B ν (2 * v + 1) = -read B ν (2 * v) ∧ 0 ≤ read B ν (2 * v) := by
  have a : (2 * v + 1) / 2 = v := by omega
  have b : 2 * v / 2 = v := by omega
  simp [read, a, b, pow_succ, pow_mul]
end Vrf.TableGauss.Witness
