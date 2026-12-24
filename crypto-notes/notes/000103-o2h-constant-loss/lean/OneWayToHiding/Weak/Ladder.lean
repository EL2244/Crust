import OneWayToHiding.Weak.SchwarzPick
import Shared.Probability.Basic
import Shared.LinearAlgebra.Logb

/-! # From ordinary measurements to none, by a ladder of strengths

We write ζ = (1 - u²)/(1 + u²), where u falls geometrically from 1. Each rung changes the run by at most a constant times
its chance of a report. Once u² is about 1/d, dropping the measurements altogether is just one more rung. So there are
O(log d) rungs, and the extractor picks one at random. -/

noncomputable section
namespace OneWayToHiding.Weak
open Matrix Shared.Quantum Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The parameter ζ of a measurement of strength `u`. -/
def zeta (u : ℝ) : ℝ := (1 - u ^ 2) / (1 + u ^ 2)

@[simp] theorem zeta_one : zeta 1 = 0 := by simp [zeta]

theorem one_sub_zeta (u : ℝ) : 1 - zeta u = 2 * u ^ 2 / (1 + u ^ 2) := by rw [zeta]; field_simp; ring

theorem one_sub_zeta_sq (u : ℝ) : 1 - zeta u ^ 2 = (2 * u / (1 + u ^ 2)) ^ 2 := by rw [zeta]; field_simp; ring

theorem zeta_sq_lt_one {u : ℝ} (pos : 0 < u) : zeta u ^ 2 < 1 := sub_pos.1 (by rw [one_sub_zeta_sq]; positivity)

theorem zeta_inv {u : ℝ} (pos : 0 < u) : zeta u⁻¹ = -zeta u := by rw [zeta, zeta]; field_simp; ring

theorem zeta_mul (u v : ℝ) : zeta (u * v) = shift (zeta u) (zeta v) := by
  have below : 1 + zeta u * zeta v = 2 * (1 + (u * v) ^ 2) / ((1 + u ^ 2) * (1 + v ^ 2)) := by rw [zeta, zeta]; field_simp; ring
  rw [shift, below, zeta, zeta, zeta]; field_simp; ring

theorem zeta_le_one (u : ℝ) : zeta u ≤ 1 := sub_nonneg.1 (by rw [one_sub_zeta]; positivity)

/-- The probability that one of the measurements reports. -/
def Run.reports (T : Run ι) (u : ℝ) (ψ : Ket ι) : ℝ := (1 - zeta u ^ 2) * T.mass (zeta u) ψ

variable (T : Run ι) (ψ : Ket ι)

theorem Run.reports_eq (u : ℝ) : T.reports u ψ = (2 * u / (1 + u ^ 2) * √(T.mass (zeta u) ψ)) ^ 2 := by
  rw [reports, mul_pow, Real.sq_sqrt (mass_nonneg ..), one_sub_zeta_sq]

theorem Run.reports_nonneg (u : ℝ) : 0 ≤ T.reports u ψ := T.reports_eq ψ u ▸ sq_nonneg _

theorem Run.sqrt_reports {u : ℝ} (hu : 0 ≤ u) : √(T.reports u ψ) = 2 * u / (1 + u ^ 2) * √(T.mass (zeta u) ψ) := by
  rw [reports_eq, Real.sqrt_sq (by positivity)]

/-! ## Climbing down -/

/-- Suppose that on each rung from u to u q, `f` falls by at most α times the mean of g (u v), where v has the law `along`. Suppose
that it is at most γ g after `t` rungs. Then it is at most α t + γ times the mean of `g`, for a law on the strengths that does not
depend on `f` or `g`. -/
theorem exists_ladder (along : Law ℝ) {q α γ : ℝ} (hq : 0 < q) (hα : 0 ≤ α) (hγ : 0 < γ) (t : ℕ) {top : ℝ} (pos : 0 < top) :
    ∃ ν : Law ℝ, ∀ f g : ℝ → ℝ, (∀ u, 0 < u → f u ≤ f (u * q) + α * along.ex fun v => g (u * v)) →
      f (top * q ^ t) ≤ γ * g (top * q ^ t) → f top ≤ (α * t + γ) * ν.ex g := by
  induction t generalizing top with
  | zero => exact ⟨.pure top, fun f g _ last => by simpa using last⟩
  | succ t ih =>
    obtain ⟨ν, below⟩ := ih (mul_pos pos hq)
    have total : 0 < α * (t + 1) + γ := by positivity
    refine ⟨(coin (α / (α * (t + 1) + γ))).bind fun first => if first then along.map (top * ·) else ν, fun f g rung last => ?_⟩
    rw [pow_succ', ← mul_assoc] at last
    rw [Law.ex_bind, ex_coin (by positivity) ((div_le_one total).2 (by linarith [mul_nonneg hα t.cast_nonneg]))]
    simp only [one_sub_div total.ne', div_mul_eq_mul_div, ← add_div, Nat.cast_succ, mul_div_cancel₀ _ total.ne', ite_true,
      Bool.false_eq_true, ite_false, Law.ex_map]
    linarith [rung top pos, below f g rung last]

/-! ## Forwards and backwards -/

/-- Step 1 of Lemma 14.3. -/
theorem Run.return_rung (same : T.inv = T) (u : ℝ) :
    ‖braket ψ (T.op (zeta (u * 2⁻¹)) *ᵥ ψ - T.op (zeta u) *ᵥ ψ)‖ ≤ 3 / 8 * (T.reports u ψ + T.reports (u * 2⁻¹) ψ) := by
  have diff : zeta (u * 2⁻¹) - zeta u = 3 / 4 * (2 * u / (1 + u ^ 2)) * (2 * (u * 2⁻¹) / (1 + (u * 2⁻¹) ^ 2)) := by
    rw [zeta, zeta]; field_simp; ring
  refine (T.pairing ..).trans ?_
  rw [same, Real.sqrt_mul (mass_nonneg ..), reports_eq, reports_eq, diff]
  generalize 2 * u / (1 + u ^ 2) = x, 2 * (u * 2⁻¹) / (1 + (u * 2⁻¹) ^ 2) = y, √(T.mass (zeta u) ψ) = A,
    √(T.mass (zeta (u * 2⁻¹)) ψ) = B
  rcases abs_choice (3 / 4 * x * y) with h | h <;> rw [h]
  · linarith [sq_nonneg (x * A - y * B)]
  · linarith [sq_nonneg (x * A + y * B)]

/-- Step 2 of Lemma 14.3. -/
theorem Run.return_last (same : T.inv = T) (some : 1 ≤ T.looks) (u : ℝ) :
    ‖braket ψ (T.op 1 *ᵥ ψ - T.op (zeta u) *ᵥ ψ)‖ ≤ (1 / 2 + T.looks * u ^ 2) * T.reports u ψ := by
  have weak := sub_nonneg.2 (zeta_le_one u)
  have close := T.sqrt_mass_one_le ψ (zeta_le_one u)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq weak,
    Real.sqrt_sq (by linarith [(Nat.one_le_cast (α := ℝ)).2 some])] at close
  refine (T.pairing ..).trans ?_
  rw [same, abs_of_nonneg weak, Real.sqrt_mul (mass_nonneg ..)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right close (Real.sqrt_nonneg _)) weak).trans_eq ?_
  rw [reports_eq, one_sub_zeta]
  generalize √(T.mass (zeta u) ψ) = A
  field_simp; ring

/-- **Lemma 14.3,** for one oracle. The amplitude with which a run there and back returns changes little between ordinary
measurements and none, unless a measurement of a random strength is likely to report. -/
theorem exists_law_bothWays (ι : Type) [Fintype ι] [DecidableEq ι] {d : ℕ} (hd : 1 ≤ d) :
    ∃ ν : Law ℝ, ∀ (T : Run ι) ψ, T.inv = T → T.looks = 2 * d →
      ‖braket ψ (T.op 1 *ᵥ ψ - T.op 0 *ᵥ ψ)‖ ≤ (2.4 + 3 / 8 * Real.logb 2 d) * ν.ex (T.reports · ψ) := by
  have one : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  obtain ⟨t, few⟩ : ∃ t : ℕ, 3 / 4 * t + (1 / 2 + 2 * d / 4 ^ t) ≤ 2.4 + 3 / 8 * Real.logb 2 d := by
    obtain ⟨t, low, high⟩ := exists_nat_pow_near (x := (8 * d : ℝ)) (y := 4) (by linarith) (by norm_num)
    have rungs (k : ℕ) (h : (4 : ℝ) ^ t ≤ 2 ^ k * d) : 2 * t ≤ k + Real.logb 2 d := by
      have := Real.logb_le_logb_of_le one_lt_two (by positivity) h
      rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Real.logb_mul (by positivity) (by positivity), Real.logb_two_two_pow,
        Real.logb_two_two_pow, Nat.cast_mul, Nat.cast_two] at this
    rw [pow_succ] at high
    refine ⟨t, ?_⟩
    rcases le_total ((4 : ℝ) ^ t) (4 * d) with h | h
    · have : 2 * d / 4 ^ t ≤ (1 : ℝ) := (div_le_iff₀ (by positivity)).2 (by linarith)
      have := rungs 2 (by linarith)
      push_cast at this; linarith
    · have : 2 * d / 4 ^ t ≤ (1 / 2 : ℝ) := (div_le_iff₀ (by positivity)).2 (by linarith)
      have := rungs 3 (by linarith)
      push_cast at this; linarith
  obtain ⟨ν, ladder⟩ := exists_ladder (law fun lower : Bool => if lower then 2⁻¹ else 1) (q := 2⁻¹) (α := 3 / 4)
    (γ := 1 / 2 + 2 * d / 4 ^ t) (by norm_num) (by norm_num) (by positivity) t one_pos
  refine ⟨ν, fun T ψ same looks => le_trans ?_ (mul_le_mul_of_nonneg_right few (ν.ex_nonneg _ (T.reports_nonneg ψ)))⟩
  rw [← zeta_one]
  refine ladder (fun u => ‖braket ψ (T.op 1 *ᵥ ψ - T.op (zeta u) *ᵥ ψ)‖) _ (fun u _ => ?_) ?_
  · rw [← sub_add_sub_cancel (T.op 1 *ᵥ ψ) (T.op (zeta (u * 2⁻¹)) *ᵥ ψ) (T.op (zeta u) *ᵥ ψ), braket_add_right]
    refine (norm_add_le ..).trans (add_le_add le_rfl ((T.return_rung ψ same u).trans_eq ?_))
    simp only [ex_law, ex_unif_bool, ite_true, Bool.false_eq_true, ite_false, mul_one]; ring
  · refine (T.return_last ψ same (by omega) _).trans_eq (congrArg (fun x => (1 / 2 + x) * _) ?_)
    rw [looks, one_mul, ← pow_mul, mul_comm t, pow_mul, div_eq_mul_inv, ← inv_pow]; norm_num

/-! ## Forwards only -/

/-- A rung of length y costs sinh y / √(cosh y), which is a little less than y. -/
theorem rung_le_length {y : ℝ} (short : |y| ≤ 1) :
    4 * zeta (Real.exp (-y / 2)) ^ 2 ≤ (1 - zeta (Real.exp (-y / 2)) ^ 4) * y ^ 2 := by
  have taylor : Real.exp y + Real.exp (-y) - y ^ 2 ∈ Set.Icc 0 (2 + y ^ 4 / 8) := by
    have up := abs_le.1 (Real.exp_bound short (n := 4) (by norm_num))
    have down := abs_le.1 (Real.exp_bound (x := -y) (by rwa [abs_neg]) (n := 4) (by norm_num))
    have fourth : |y| ^ 4 = y ^ 4 := Even.pow_abs (by decide) y
    have := pow_le_one₀ (n := 4) (abs_nonneg y) short
    simp only [sum_range_succ, sum_range_zero, Nat.factorial, abs_neg, fourth] at up down this
    norm_num at up down
    constructor <;> linarith [up.1, up.2, down.1, down.2, show 0 ≤ y ^ 4 by positivity]
  have small : (y ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (sq_nonneg y) (sq_abs y ▸ pow_le_one₀ (abs_nonneg y) short)
  have key : (Real.exp y + Real.exp (-y)) ^ 2 - 4 ≤ 2 * (Real.exp y + Real.exp (-y)) * y ^ 2 := by
    linarith [pow_le_pow_left₀ taylor.1 taylor.2 2, mul_le_mul_of_nonneg_left small (sq_nonneg (y ^ 2)), sq_nonneg (y ^ 2)]
  rw [zeta, ← Real.exp_nat_mul, show (2 : ℕ) * (-y / 2) = -y by push_cast; ring]
  rw [show Real.exp y = (Real.exp (-y))⁻¹ by rw [Real.exp_neg, inv_inv]] at key
  have pos := Real.exp_pos (-y)
  generalize Real.exp (-y) = s at key pos
  calc 4 * ((1 - s) / (1 + s)) ^ 2 = 4 * s ^ 2 / (1 + s) ^ 4 * ((s⁻¹ + s) ^ 2 - 4) := by field_simp; ring
    _ ≤ 4 * s ^ 2 / (1 + s) ^ 4 * (2 * (s⁻¹ + s) * y ^ 2) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = (1 - ((1 - s) / (1 + s)) ^ 4) * y ^ 2 := by field_simp; ring

/-- Step 1 of Lemma 14.4, for one rung. -/
theorem Run.state_rung {u y : ℝ} (pos : 0 < u) (nonneg : 0 ≤ y) (short : y ≤ 1) :
    ‖T.op (zeta (u * Real.exp (-y))) *ᵥ ψ - T.op (zeta u) *ᵥ ψ‖₂ ≤ y * √(T.reports (u * Real.exp (-y / 2)) ψ) := by
  have cheap := rung_le_length (y := y) (by rwa [abs_of_nonneg nonneg])
  have half := Real.exp_pos (-y / 2)
  rw [show Real.exp (-y) = Real.exp (-y / 2) * Real.exp (-y / 2) by rw [← Real.exp_add, add_halves], ← mul_assoc]
  generalize Real.exp (-y / 2) = r at cheap half
  have close := T.schwarz_pick (zeta_sq_lt_one (mul_pos pos half)).le (zeta_sq_lt_one half) ψ
  rw [← zeta_inv half, ← zeta_mul, ← zeta_mul, mul_inv_cancel_right₀ half.ne', ← reports] at close
  have weight : 0 < 1 - zeta r ^ 4 := by linarith [pow_lt_one₀ (sq_nonneg _) (zeta_sq_lt_one half) two_ne_zero]
  refine (norm₂_eq_sqrt _).trans_le (Real.sqrt_le_iff.2 ⟨by positivity, le_of_mul_le_mul_left (close.trans ?_) weight⟩)
  rw [mul_pow, Real.sq_sqrt (reports_nonneg ..), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right cheap (reports_nonneg ..)

/-- Step 2 of Lemma 14.4. -/
theorem Run.state_last {u : ℝ} (hu : 0 ≤ u) : ‖T.op 1 *ᵥ ψ - T.op (zeta u) *ᵥ ψ‖₂ ≤ u * √T.looks * √(T.reports u ψ) := by
  refine (T.hybrid ψ (zeta_le_one u)).trans_eq ?_
  rw [one_sub_zeta, T.sqrt_reports ψ hu, Real.sqrt_mul (Nat.cast_nonneg _)]; ring

/-- **Lemma 14.4,** with a mean over the strengths in place of their maximum. -/
theorem exists_law_forwards (ι : Type) [Fintype ι] [DecidableEq ι] {d : ℕ} (hd : 1 ≤ d) :
    ∃ ν : Law ℝ, ∀ (T : Run ι) ψ, T.looks = d →
      ‖T.op 1 *ᵥ ψ - T.op 0 *ᵥ ψ‖₂ ≤ (Real.log d / 2 + 1) * ν.ex fun u => √(T.reports u ψ) := by
  have log := Real.log_natCast_nonneg d
  obtain ⟨t, y, nonneg, short, total⟩ : ∃ (t : ℕ) (y : ℝ), 0 ≤ y ∧ y ≤ 1 ∧ y * t = Real.log d / 2 := by
    obtain ⟨t, many⟩ := exists_nat_gt (Real.log d)
    have pos := log.trans_lt many
    exact ⟨t, Real.log d / 2 / t, by positivity, (div_le_iff₀ pos).2 (by linarith), div_mul_cancel₀ _ pos.ne'⟩
  obtain ⟨ν, ladder⟩ := exists_ladder (.pure (Real.exp (-y / 2))) (Real.exp_pos (-y)) nonneg one_pos t one_pos
  refine ⟨ν, fun T ψ looks => ?_⟩
  rw [← zeta_one, ← total]
  refine ladder (fun u => ‖T.op 1 *ᵥ ψ - T.op (zeta u) *ᵥ ψ‖₂) _ (fun u pos => ?_) ?_
  · exact (norm₂_triangle ..).trans (add_le_add le_rfl (T.state_rung ψ pos nonneg short))
  · refine (T.state_last ψ (by positivity)).trans_eq (congrArg (· * _) ?_)
    rw [looks, one_mul, ← Real.exp_log (Nat.cast_pos.2 hd : (0 : ℝ) < d), ← Real.exp_half, ← Real.exp_nat_mul,
      ← Real.exp_add, ← Real.exp_zero]
    exact congrArg _ (by linarith)

end OneWayToHiding.Weak
