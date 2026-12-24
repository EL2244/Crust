import OTThreshold.Dichotomy.Calibration
import OTThreshold.PlainCommunication.Independent

/-! # From forecasts of signs to the law of an output (the second half of Proposition 12.5)

Let `z` hold a calibrated forecast of the event that the other party's output is `y`, for every `y`. These forecasts are
nearly a probability distribution, and no efficient test can tell the true output from one that is drawn from it. -/

noncomputable section
namespace OTThreshold.Dichotomy
open Complexity Cryptography Filter Finset

variable {V Y : Type} {J : Set ℕ} {δ ε : ℝ} {n : ℕ}

/-- The bit whose sign is `1` if the output `y'` is `y`, and `-1` otherwise. -/
def differs [DecidableEq Y] (y y' : Y) : F2 := if y' = y then 0 else 1

/-- Nonnegative weights are a multiple of a law. -/
theorem exists_normalized [Fintype Y] [Nonempty Y] {p : Y → ℝ} (nonneg : ∀ y, 0 ≤ p y) :
    ∃ ν : Law Y, ∀ φ : Y → ℝ, ∑ y, p y * φ y = (∑ y, p y) * ν.ex φ := by
  have total := sum_nonneg fun y (_ : y ∈ univ) => nonneg y
  by_cases zero : ∑ y, p y = 0
  · exact ⟨unif Y, fun φ => by simp [(sum_eq_zero_iff_of_nonneg fun y _ => nonneg y).1 zero _ (mem_univ _)]⟩
  · refine ⟨.ofMass (fun y => p y / ∑ y, p y) (fun y => div_nonneg (nonneg y) total) (by rw [← sum_div, div_self zero]),
      fun φ => ?_⟩
    rw [Law.ex_ofMass, mul_sum]
    exact sum_congr rfl fun y _ => by field_simp

theorem advantage_eq (D : V → Law F2) (μ ν : Law V) :
    advantage D μ ν = |(μ.ex fun v => (D v).ex bitSign) - ν.ex fun v => (D v).ex bitSign| / 2 := by
  have mean (μ : Law V) : (μ.ex fun v => (D v).ex bitSign) = 1 - 2 * (μ.bind D).pr (· = 1) :=
    (μ.bind D).ex_bitSign fun b => b
  rw [mean, mean, sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_two, abs_sub_comm, advantage]
  ring

variable [Coded V] [Coded Y] [Fintype Y] [DecidableEq Y] {ρ : ℕ → Law (V × Y)} {Z : ℕ → V → Law (Fin n)}
  {value : Y → Fin n → Estimate}
  (calibrated : ∀ y, Calibrated J δ (fun κ => (ρ κ).map fun p => (p.1, differs y p.2)) Z (value y))
include calibrated

/-- A test's answer on the true output is, on average, the sum of its answers weighted by the forecast probabilities. -/
theorem abs_ex_sub_weighted_le {D : ℕ → V × Fin n × Y → Law F2} (hD : PPT D) : ∀ᶠ κ in along J,
    |(ρ κ).ex fun p => (Z κ p.1).ex fun z => (D κ (p.1, z, p.2)).ex bitSign -
      ∑ y, (1 + (value y z).val) / 2 * (D κ (p.1, z, y)).ex bitSign| ≤ Fintype.card Y * δ / 2 := by
  have each (y : Y) := calibrated y (.ofTest (D := fun κ p => D κ (p.1, p.2, y)) (by efficient [hD.call]))
  refine (eventually_all.2 each).mono fun κ small => ?_
  have split (s : Y → ℝ) (z : Fin n) (y' : Y) : s y' - ∑ y, (1 + (value y z).val) / 2 * s y =
      (∑ y, (bitSign (differs y y') - (value y z).val) * s y) / 2 := by
    rw [show s y' = ∑ y, if y' = y then s y else 0 by simp, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun y _ => ?_
    by_cases same : y' = y <;> simp only [differs, same, ite_true, ite_false, bitSign_zero, bitSign_one] <;> ring
  simp only [Predictor.mean_ofTest, Law.ex_map] at small
  simp only [fun v z => split (fun y => (D κ (v, z, y)).ex bitSign) z, Law.ex_div_const, Law.ex_sum, abs_div, abs_two]
  gcongr
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => small y).trans_eq (by simp))

theorem explains_of_calibrated (le : Fintype.card Y * δ ≤ 2 * ε) : Explains J ε Z ρ := by
  have := (ρ 0).nonempty.map Prod.snd
  let total (z : Fin n) : ℝ := ∑ y, (1 + (value y z).val) / 2
  choose ν weighted using fun z => exists_normalized (p := fun y => (1 + (value y z).val) / 2)
    fun y => by linarith [(abs_le.1 (value y z).abs_cast_le).1]
  -- The test that only asks whether the forecasts add up to less than 1 shows that they nearly add up to 1.
  choose short deficit using fun z => exists_bitSign_mul_eq_abs (1 - total z)
  have sums := abs_ex_sub_weighted_le calibrated (D := fun _ w => .pure (short w.2.1)) (by efficient [ptime_table short])
  refine ⟨ν, fun D hD => ?_⟩
  filter_upwards [abs_ex_sub_weighted_le calibrated hD, sums] with κ real sums
  simp only [weighted, Law.ex_pure, Law.ex_const, ← one_sub_mul] at real sums
  have normalizing (v : V) (z : Fin n) :
      |total z * (ν z).ex (fun y => (D κ (v, z, y)).ex bitSign) - (ν z).ex fun y => (D κ (v, z, y)).ex bitSign| ≤
        (1 - total z) * bitSign (short z) := by
    rw [deficit, abs_sub_comm, ← one_sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) <|
      Law.abs_ex_le_const _ fun _ => Law.abs_ex_le_const _ fun _ => (abs_bitSign _).le
  have ideal := ((ρ κ).abs_ex_sub_le fun p => (Z κ p.1).abs_ex_sub_le (normalizing p.1)).trans ((le_abs_self _).trans sums)
  simp only [Law.ex_sub] at real
  rw [advantage_eq, div_le_iff₀ two_pos]
  exact ((abs_sub_le _ _ _).trans (add_le_add real ideal)).trans (by linarith)

end OTThreshold.Dichotomy
