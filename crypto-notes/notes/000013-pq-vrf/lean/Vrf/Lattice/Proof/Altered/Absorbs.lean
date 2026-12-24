import Vrf.Lattice.Proof.Altered.Plan
/-! # The small terms fit under the honest calls -/
noncomputable section
namespace Vrf.Lattice.Altered
open Classical Common Vrf.Core
open scoped ENNReal

theorem work_add {q d a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : work q d a + b ≤ work q d (a + b) := by
  have := Real.sqrt_le_sqrt (le_add_of_nonneg_right hb : a ≤ a + b)
  have := Real.sqrt_nonneg (q * d)
  unfold work
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt (add_nonneg ha hb)]
theorem spoilt_le {P : Params} [NeZero P.q] {e : ℕ} (n : ℕ) (hk : KeyBound P e) (hw : Wild P e) :
    spoilt P n ≤ (2 * n + 1) * 2⁻¹ ^ e := by
  have one : mean (keys P) (fun k => mean (ends P) fun o => ind (∃ y, o = some y ∧ Bounded y ∧ Clash k.1 k.2 y)) ≤
      2⁻¹ ^ e + 2⁻¹ ^ e := by
    rw [mean_comm]
    refine (mean_mono _ fun o _ => ?_).trans ((mean_add_const ..).trans_le (add_le_add_left hw _))
    by_cases h : ∃ y, o = some y ∧ Bounded y ∧ ¬ Fine y
    · rw [ind_pos h]; exact (mean_ind_le_one ..).trans le_self_add
    · rw [ind_neg h, zero_add]
      by_cases f : ∃ y, o = some y ∧ Fine y
      · obtain ⟨y, rfl, f⟩ := f
        exact (mean_ind_mono _ fun k _ ⟨y', e, _, c⟩ => by cases e; exact c).trans (hk.2 y f)
      · exact (mean_le _ fun k _ => (ind_neg fun ⟨y, e, b, _⟩ => h ⟨y, e, b, fun g => f ⟨y, e, g⟩⟩).le).trans zero_le
  rw [spoilt, mean_add, mean_mul]
  exact (add_le_add hk.1 (mul_le_mul_right one _)).trans_eq (by ring)
theorem absorbs : Absorbs := fun P _ q d h N hk hw => by
  have s : (spoilt P (4096 * N)).toReal ≤ (2 * (4096 * N) + 1) * 2⁻¹ ^ (P.T + 12) := by
    have := ENNReal.toReal_mono (by finiteness) (spoilt_le (4096 * N) hk hw)
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)] at this
    simpa using this
  have w := work_add (q := q) (d := d) (a := h + 1) (b := 2 * N + 17) (by positivity) (by positivity)
  rw [show (h + 1 + (2 * N + 17) : ℝ) = h + 2 * N + 18 by ring] at w
  refine (add_le_add_right (s.trans (?_ : _ ≤ (2 * N + 17 : ℝ) / 2 ^ P.T)) _).trans ?_
  · rw [pow_add, inv_pow, div_eq_mul_inv, mul_comm (2 ^ P.T : ℝ)⁻¹, ← mul_assoc]
    gcongr; norm_num; linarith
  · rw [← add_div]; gcongr
end Vrf.Lattice.Altered
