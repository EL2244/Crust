import Shared.Probability.Basic
import Shared.Probability.Concentration.Jensen
import Shared.Probability.Concentration.SubGaussian

/-!
# Exponential moments

All the estimates for Lemma 10.2 have the form `E exp Y ≤ exp m`. Such a bound says that `Y` is at most about `m`,
with an exponential tail. These are the rules for working with it.
-/

namespace SecretSBoxes.LowDegree
open Real

variable {α β : Type} {μ : Law α} {Y : α → ℝ} {m : ℝ}

theorem ex_exp_le_iff : (μ.ex fun a => exp (Y a)) ≤ exp m ↔ (μ.ex fun a => exp (Y a - m)) ≤ 1 := by
  simp only [exp_sub, μ.ex_div_const, div_le_one (exp_pos m)]

/-- The bound can be scaled down. -/
theorem ex_exp_mul_le (h : (μ.ex fun a => exp (Y a)) ≤ exp m) {t : ℝ} (t_nonneg : 0 ≤ t) (t_le : t ≤ 1) :
    (μ.ex fun a => exp (Y a * t)) ≤ exp (m * t) := by
  rw [ex_exp_le_iff] at h ⊢
  calc (μ.ex fun a => exp (Y a * t - m * t))
      ≤ μ.ex fun a => 1 - t + t * exp (Y a - m) :=
        μ.ex_mono fun a => sub_mul (Y a) m t ▸ exp_mul_le_one_sub_add_mul_exp t_nonneg t_le _
    _ ≤ 1 := by
        rw [μ.ex_add, μ.ex_const, μ.ex_const_mul]
        nlinarith

/-- Bounds can be averaged in the exponent. -/
theorem ex_exp_ex_le (ν : Law β) {Y : α → β → ℝ} {m : β → ℝ} (h : ∀ b, (μ.ex fun a => exp (Y a b)) ≤ exp (m b)) :
    (μ.ex fun a => exp (ν.ex (Y a))) ≤ exp (ν.ex m) := by
  rw [ex_exp_le_iff]
  calc (μ.ex fun a => exp (ν.ex (Y a) - ν.ex m))
      ≤ μ.ex fun a => ν.ex fun b => exp (Y a b - m b) :=
        μ.ex_mono fun a => ν.ex_sub (Y a) m ▸ ν.jensen_exp _
    _ = ν.ex fun b => μ.ex fun a => exp (Y a b - m b) := μ.ex_comm ν _
    _ ≤ 1 := ν.ex_le_const fun b => ex_exp_le_iff.1 (h b)

/-- One exponential moment bounds all the ordinary moments. -/
theorem ex_pow_le_of_ex_exp_le (h : (μ.ex fun a => exp (Y a)) ≤ exp m) (Y_nonneg : ∀ a, 0 ≤ Y a) (m_nonneg : 0 ≤ m)
    {p : ℕ} (p_pos : 0 < p) : (μ.ex fun a => Y a ^ p) ≤ (m + p) ^ p := by
  have p_pos : (0 : ℝ) < p := by exact_mod_cast p_pos
  have pos : 0 < m + p := by linarith
  have pointwise (a : α) : Y a ^ p / (m + p) ^ p ≤ exp (Y a * (p / (m + p)) - p) :=
    calc Y a ^ p / (m + p) ^ p = (Y a / (m + p)) ^ p := (div_pow _ _ _).symm
      _ ≤ exp (Y a / (m + p) - 1) ^ p :=
          pow_le_pow_left₀ (div_nonneg (Y_nonneg a) pos.le) (by linarith [add_one_le_exp (Y a / (m + p) - 1)]) p
      _ = _ := by rw [← exp_nat_mul]; congr 1; ring
  rw [← div_le_one (pow_pos pos p), ← μ.ex_div_const]
  refine (μ.ex_mono pointwise).trans (ex_exp_le_iff.1 ?_)
  refine (ex_exp_mul_le h (by positivity) ((div_le_one pos).2 (by linarith))).trans (exp_le_exp.2 ?_)
  rw [← mul_div_assoc, div_le_iff₀ pos]
  nlinarith

/-- If `Y` has Gaussian tails and takes few values, then its square has an exponential moment. -/
theorem ex_exp_sq_le {v : ℝ} (v_pos : 0 < v) (tails : ∀ l, (μ.ex fun a => exp (l * Y a)) ≤ exp (v * l ^ 2 / 2))
    {values : Finset ℝ} (mem : ∀ a, Y a ∈ values) : (μ.ex fun a => exp (Y a ^ 2 / (2 * v))) ≤ values.card := by
  -- The parabola touches its tangent at the value that `Y` takes.
  let tangent (y : ℝ) (a : α) : ℝ := exp (y / v * Y a - v * (y / v) ^ 2 / 2)
  have touches (a : α) : exp (Y a ^ 2 / (2 * v)) = tangent (Y a) a := congrArg exp (by field_simp; ring)
  calc (μ.ex fun a => exp (Y a ^ 2 / (2 * v)))
      ≤ μ.ex fun a => ∑ y ∈ values, tangent y a :=
        μ.ex_mono fun a => (touches a).trans_le
          (Finset.single_le_sum (f := (tangent · a)) (fun _ _ => (exp_pos _).le) (mem a))
    _ = ∑ y ∈ values, μ.ex (tangent y) := μ.ex_sum _ _
    _ ≤ ∑ _y ∈ values, 1 := Finset.sum_le_sum fun y _ => ex_exp_le_iff.1 (tails (y / v))
    _ = values.card := by simp

end SecretSBoxes.LowDegree
