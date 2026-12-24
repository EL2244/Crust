import ShannonKEM.Quantum.Solver.Plan
import Shared.LinearAlgebra.Estimates
/-!
# Many runs do not mislead

Chernoff bounds for the walk and for a plain count. They depend on the variance, so that a rare event
needs fewer runs: a gap `s` between two rates shows after about `ζ / s²` runs, where `ζ` bounds the
variance plus the gap.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Finset Real
variable {p ρ s ζ : ℝ}

/-- The moment generating function of one outcome minus `ρ`. -/
def mgf (p ρ θ : ℝ) : ℝ := p * exp (θ * (1 - ρ)) + (1 - p) * exp (-(θ * ρ))

theorem exp_le_quartic {x : ℝ} (h : |x| ≤ 1) : exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 6 := by
  have bound := le_of_abs_le (exp_bound h (n := 4) (by norm_num))
  rw [← abs_pow, abs_of_nonneg (show 0 ≤ x ^ 4 by positivity)] at bound
  norm_num [sum_range_succ, Nat.factorial] at bound
  linarith [show 0 ≤ x ^ 4 by positivity]

theorem exists_mgf_le (h0 : 0 ≤ p) (hρ : ρ ≤ 1) (hs : 0 < s) (gap : p ≤ ρ - s)
    (hζ : ρ * (1 - ρ) + s ≤ ζ) : ∃ θ, 0 ≤ θ ∧ θ ≤ 1 ∧ mgf p ρ θ ≤ exp (-(s ^ 2 / (2 * ζ))) := by
  have ρ0 : 0 ≤ ρ := by linarith
  have ρ1 := sub_nonneg.2 hρ
  have sζ : s ≤ ζ := by linarith [mul_nonneg ρ0 ρ1]
  have ζ0 : 0 < ζ := hs.trans_le sζ
  obtain ⟨θ, θ0, θ1, hθ, best⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ * ζ = s ∧
      s ^ 2 / (2 * ζ) = θ * s - θ ^ 2 * ζ / 2 :=
    ⟨s / ζ, by positivity, (div_le_one ζ0).2 sζ, by field_simp, by field_simp; ring⟩
  refine ⟨θ, θ0, θ1, le_trans ?_ (add_one_le_exp _)⟩
  have rise {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 2 * x / 2 := by
    linarith [exp_le_quartic (abs_le.2 ⟨by linarith, x1⟩), pow_nonneg x0 3,
      mul_le_mul_of_nonneg_left x1 (pow_nonneg x0 3)]
  have fall {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    linarith [exp_le_quartic (x := -x) (abs_le.2 ⟨by linarith, by linarith⟩),
      mul_le_mul_of_nonneg_left x1 (pow_nonneg x0 3)]
  have up := rise (mul_nonneg θ0 ρ1) (by linarith [mul_nonneg θ0 ρ0])
  have down := fall (mul_nonneg θ0 ρ0) (by linarith [mul_nonneg θ0 ρ1])
  -- The cubic term is covered by the gap.
  have cubic : p * (1 - ρ) * (θ * (1 - ρ)) ≤ ρ - p := by
    linarith [mul_le_mul_of_nonneg_right (show p * (1 - ρ) ≤ ρ by linarith [mul_nonneg h0 ρ0])
      (mul_nonneg θ0 ρ1), mul_le_mul_of_nonneg_left hζ θ0, mul_nonneg θ0 hs.le]
  rw [mgf, best]
  linarith [mul_le_mul_of_nonneg_left up h0,
    mul_le_mul_of_nonneg_left down (show 0 ≤ 1 - p by linarith),
    mul_le_mul_of_nonneg_left hζ (sq_nonneg θ),
    mul_le_mul_of_nonneg_left cubic (mul_nonneg (sq_nonneg θ) ρ1),
    mul_nonneg (mul_nonneg (sq_nonneg θ) ρ1) (show 0 ≤ ρ - p by linarith),
    mul_nonneg (mul_nonneg θ0 (show 0 ≤ 1 - θ / 2 by linarith)) (sub_nonneg.2 gap)]

/-- One step of Chernoff's method. -/
theorem mix_le_exp {θ c a b x : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : mgf p ρ θ ≤ exp (-c))
    (ha : a ≤ exp (x + c + θ * (1 - ρ))) (hb : b ≤ exp (x + c + -(θ * ρ))) :
    p * a + (1 - p) * b ≤ exp x := by
  rw [exp_add (x + c)] at ha hb
  have := mul_le_mul_of_nonneg_left h (exp_pos (x + c)).le
  rw [← exp_add, add_neg_cancel_right, mgf] at this
  linarith [mul_le_mul_of_nonneg_left ha h0, mul_le_mul_of_nonneg_left hb (sub_nonneg.2 h1)]

/-- A walk with negative drift hardly ever survives for long. -/
theorem Walk.alive_le_exp (w : Walk) (h0 : 0 ≤ p) (hs : 0 < s) (gap : p ≤ w.balance - s)
    (hζ : w.balance * (1 - w.balance) + s ≤ ζ) (n : ℕ) :
    w.alive p n ≤ exp (1 - n * (s ^ 2 / (2 * ζ))) := by
  have h1 : p ≤ 1 := by linarith [w.balance_le_one]
  obtain ⟨θ, θ0, θ1, hθ⟩ := exists_mgf_le h0 w.balance_le_one hs gap hζ
  generalize s ^ 2 / (2 * ζ) = c at hθ
  have from_level (x : ℕ) : w.survives p n x ≤ exp (θ * (x / w.unit) - n * c) := by
    induction n generalizing x with
    | zero =>
      exact one_le_exp (by simpa using mul_nonneg θ0 (div_nonneg x.cast_nonneg w.unit_pos.le))
    | succ n ih =>
      refine mix_le_exp h0 h1 hθ ((ih _).trans (exp_le_exp.2 ?_)) ?_
      · rw [Nat.cast_succ n, Nat.cast_add, add_div, w.up_div]; linarith
      · split_ifs with h
        · refine (ih _).trans (exp_le_exp.2 ?_)
          rw [Nat.cast_succ n, Nat.cast_sub (by omega), sub_div, Walk.balance]; linarith
        · exact (exp_pos _).le
  have : ∑ x ∈ range w.up, w.survives p n x ≤ ∑ _x ∈ range w.up, exp (1 - n * c) :=
    sum_le_sum fun x hx => (from_level x).trans <| exp_le_exp.2 <| by
      have : (x : ℝ) / w.unit ≤ w.up / w.unit :=
        div_le_div_of_nonneg_right (Nat.cast_le.2 (mem_range.1 hx).le) w.unit_pos.le
      rw [w.up_div] at this
      linarith [mul_le_mul_of_nonneg_left this θ0, mul_nonneg θ0 w.balance_nonneg]
  rw [sum_const, card_range, nsmul_eq_mul] at this
  rw [Walk.alive, div_le_iff₀ w.unit_pos, Walk.unit]
  linarith [mul_nonneg (exp_pos (1 - n * c)).le (Nat.cast_nonneg (α := ℝ) w.down)]

theorem fewer_mem (h0 : 0 ≤ p) (h1 : p ≤ 1) (n m : ℕ) : 0 ≤ fewer p n m ∧ fewer p n m ≤ 1 := by
  induction n generalizing m with
  | zero => rw [fewer]; split_ifs <;> norm_num
  | succ n ih => rw [fewer]; constructor <;> nlinarith [ih m, ih (m - 1)]

theorem fewer_zero (n : ℕ) : fewer p n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fewer, ih]

/-- A low rate gives a low count. -/
theorem one_sub_fewer_le (h0 : 0 ≤ p) (hρ : ρ ≤ 1) (hs : 0 < s) (gap : p ≤ ρ - s)
    (hζ : ρ * (1 - ρ) + s ≤ ζ) {n m : ℕ} (hm : ρ * n ≤ m) :
    1 - fewer p n m ≤ exp (-(n * (s ^ 2 / (2 * ζ)))) := by
  obtain ⟨θ, θ0, -, hθ⟩ := exists_mgf_le h0 hρ hs gap hζ
  generalize s ^ 2 / (2 * ζ) = c at hθ
  suffices 1 - fewer p n m ≤ exp (θ * (ρ * n - m) - n * c) from
    this.trans (exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hm θ0]))
  clear hm
  induction n generalizing m with
  | zero => rw [fewer]; split_ifs with h <;> simp [h, (exp_pos _).le]
  | succ n ih =>
    have : (m : ℝ) ≤ (m - 1 : ℕ) + 1 := by exact_mod_cast (by omega : m ≤ m - 1 + 1)
    rw [show 1 - fewer p (n + 1) m = p * (1 - fewer p n (m - 1)) + (1 - p) * (1 - fewer p n m) by
      rw [fewer]; ring, Nat.cast_succ]
    exact mix_le_exp h0 (by linarith) hθ
      ((ih (m := m - 1)).trans (exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left this θ0])))
      ((ih (m := m)).trans (exp_le_exp.2 (by linarith)))

/-- A high rate gives a high count. -/
theorem fewer_le (h1 : p ≤ 1) (hρ : 0 ≤ ρ) (hs : 0 < s) (gap : ρ + s ≤ p)
    (hζ : ρ * (1 - ρ) + s ≤ ζ) {n m : ℕ} (hm : m ≤ ρ * n + 1) :
    fewer p n m ≤ exp (-(n * (s ^ 2 / (2 * ζ)))) := by
  obtain ⟨θ, θ0, -, hθ⟩ := exists_mgf_le (p := 1 - p) (ρ := 1 - ρ) (ζ := ζ) (by linarith)
    (by linarith) hs (by linarith) (by linarith)
  generalize s ^ 2 / (2 * ζ) = c at hθ
  suffices fewer p n m ≤ exp (θ * (m - 1 - ρ * n) - n * c) from
    this.trans (exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hm θ0]))
  clear hm
  induction n generalizing m with
  | zero =>
    rcases m with _ | m
    · exact (fewer_zero 0).trans_le (exp_pos _).le
    · rw [fewer, ite_eq_right m.succ_ne_zero]
      exact one_le_exp (by simpa using mul_nonneg θ0 m.cast_nonneg)
  | succ n ih =>
    rcases m with _ | m
    · exact (fewer_zero _).trans_le (exp_pos _).le
    rw [show fewer p (n + 1) (m + 1) = (1 - p) * fewer p n (m + 1) + (1 - (1 - p)) * fewer p n m by
      rw [fewer, Nat.add_sub_cancel]; ring]
    exact mix_le_exp (by linarith) (by linarith) hθ
      ((ih (m := m + 1)).trans (exp_le_exp.2 (by push_cast; linarith)))
      ((ih (m := m)).trans (exp_le_exp.2 (by push_cast; linarith)))

end ShannonKEM.KEM.Solver
