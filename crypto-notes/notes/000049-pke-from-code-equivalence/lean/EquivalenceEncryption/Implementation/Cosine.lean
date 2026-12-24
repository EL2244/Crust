import EquivalenceEncryption.Implementation.Reals
import Shared.LinearAlgebra.Numerical
import Shared.LinearAlgebra.Taylor

/-! # Computing π and the cosine

The cosine of a bounded number is given by its Taylor series. The number `π / 2` is the limit of the iteration `x ↦ x + cos x`. -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Real

/-! ## The Taylor series -/

/-- The `k`-th derivative of the cosine at zero. -/
def cosDerivative (k : ℕ) : ℚ := if k % 2 = 0 then (-1) ^ (k / 2) else 0

theorem cast_cosDerivative (k : ℕ) : (cosDerivative k : ℝ) = iteratedDeriv k cos 0 := by
  obtain ⟨m, rfl | rfl⟩ := k.even_or_odd' <;> simp [cosDerivative]

/-- Enough terms of the series for `j` binary digits, if `|x| ≤ 9`. -/
def cosSeries (j : ℕ) (x : ℚ) : ℚ := ∑ k ∈ Finset.range (j + 36), cosDerivative k / k.factorial * x ^ k

theorem abs_cosSeries_sub_le (j : ℕ) {x : ℚ} (bound : |(x : ℝ)| ≤ 9) : |cosSeries j x - cos x| ≤ 1 / 2 ^ j := by
  have taylor := abs_sub_taylor_le (a := 0) (x := x) (M := 1) (iteratedDeriv · cos) (j + 36)
    (fun k _ t _ => by rw [iteratedDeriv_succ]; exact (differentiable_iteratedDeriv_cos k t).hasDerivAt)
    fun _ _ => abs_iteratedDeriv_cos_le_one ..
  have series : (cosSeries j x : ℝ) = ∑ k ∈ Finset.range (j + 36), iteratedDeriv k cos 0 / k.factorial * x ^ k := by
    simp [cosSeries, cast_cosDerivative]
  have exponential : exp 18 ≤ 2 ^ 36 := by numerical
  have term : (18 : ℝ) ^ (j + 36) / (j + 36).factorial ≤ 2 ^ 36 := (pow_div_factorial_le_exp 18 (by norm_num) _).trans exponential
  calc |cosSeries j x - cos x| ≤ 1 / (j + 36).factorial * |(x : ℝ)| ^ (j + 36) := by
        rw [abs_sub_comm, series]
        simpa only [iteratedDeriv_zero, sub_zero] using taylor
    _ ≤ 1 / (j + 36).factorial * (18 / 2) ^ (j + 36) := by gcongr; linarith
    _ = 18 ^ (j + 36) / (j + 36).factorial / 2 ^ (j + 36) := by rw [div_pow]; field_simp
    _ ≤ 2 ^ 36 / 2 ^ (j + 36) := by gcongr
    _ = 1 / 2 ^ j := by rw [pow_add]; field_simp

/-! ## The number π -/

/-- Near `π / 2`, the map `x ↦ x + cos x` divides the distance from `π / 2` by four or more. -/
theorem abs_add_cos_sub_le {x : ℝ} (near : |x - π / 2| ≤ 1) : |x + cos x - π / 2| ≤ |x - π / 2| / 4 := by
  calc |x + cos x - π / 2| = |x - π / 2 - sin (x - π / 2)| := by rw [sin_sub_pi_div_two]; congr 1; ring
    _ ≤ |x - π / 2| ^ 3 / 6 := abs_sub_sin_le _
    _ ≤ |x - π / 2| / 4 := by linarith [pow_le_of_le_one (abs_nonneg _) near three_ne_zero, abs_nonneg (x - π / 2)]

/-- One step of that iteration, from `m / 2ⁱ⁺³` to a number with one more binary digit. -/
def refinePi (i m : ℕ) : ℕ := roundDown (i + 4) (m / 2 ^ (i + 3) + cosSeries (i + 3) (m / 2 ^ (i + 3)))

/-- About `2ⁱ⁺³ π / 2`. -/
def piDigits : ℕ → ℕ
  | 0 => 8
  | i + 1 => refinePi i (piDigits i)

theorem abs_piDigits_sub_le (i : ℕ) : |piDigits i / 2 ^ (i + 3) - π / 2| ≤ 1 / 2 ^ i := by
  have ⟨lower, upper⟩ := And.intro pi_gt_three pi_le_four
  induction i with
  | zero => exact abs_le.2 ⟨by norm_num [piDigits]; linarith, by norm_num [piDigits]; linarith⟩
  | succ i ih =>
    obtain ⟨x, hx⟩ : ∃ x : ℚ, x = piDigits i / 2 ^ (i + 3) := ⟨_, rfl⟩
    rw [show (piDigits i / 2 ^ (i + 3) : ℝ) = x by simp [hx]] at ih
    have unit : (1 : ℝ) / 2 ^ i ≤ 1 := div_le_self zero_le_one (one_le_pow₀ one_le_two)
    have near := abs_le.1 ih
    -- The new error comes from the iteration, from the series and from rounding.
    have iteration := abs_le.1 (abs_add_cos_sub_le (ih.trans unit))
    have series := abs_le.1 (abs_cosSeries_sub_le (i + 3) (x := x) (abs_le.2 ⟨by linarith, by linarith⟩))
    rw [pow_add, ← div_div] at series
    have nonneg : (0 : ℝ) ≤ x + cosSeries (i + 3) x := by linarith
    have rounding := roundDown_spec (y := x + cosSeries (i + 3) x) (by exact_mod_cast nonneg) (i + 4)
    rw [Rat.cast_add, show (1 : ℝ) / 2 ^ (i + 4) = 1 / 2 ^ i / 16 by rw [pow_add, ← div_div]; norm_num] at rounding
    rw [piDigits, refinePi, ← hx, show (1 : ℝ) / 2 ^ (i + 1) = 1 / 2 ^ i / 2 by rw [pow_succ, ← div_div]]
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem piDigits_lt (i : ℕ) : piDigits i < 2 ^ (i + 5) := by
  have unit : (1 : ℝ) / 2 ^ i ≤ 1 := div_le_self zero_le_one (one_le_pow₀ one_le_two)
  have small : (piDigits i : ℝ) / 2 ^ (i + 3) < 2 ^ 2 := by linarith [(abs_le.1 (abs_piDigits_sub_le i)).2, pi_le_four]
  rw [div_lt_iff₀' (by positivity), ← pow_add] at small
  exact_mod_cast small

/-! ## Running times -/

universe u
variable {α : Type u} {e : α → Tree} {j : α → ℕ} {r : α → ℚ} {x : α → ℝ}

@[ptime] theorem btime_cosSeries (hj : PTime e j) (hr : BTime e r) : BTime e fun a => cosSeries (j a) (r a) := by
  unfold cosSeries
  polytime

@[ptime] theorem btime_piDigits (hj : PTime e j) : BTime e fun a => piDigits (j a) :=
  BTime.recurrence (σ := fun _ => piDigits) (k := fun a => j a + 5) (fun _ => refinePi) (fun _ _ _ => rfl)
    (PTime.pbound (by polytime)) (fun _ i le => (piDigits_lt i).trans_le (Nat.pow_le_pow_right two_pos (by omega))) hj (.const 8)
    (by polytime)

@[ptime] theorem PReal.pi : PReal e fun _ => π := by
  refine ⟨fun a => 2 * (piDigits (a.2 + 1) / 2 ^ (a.2 + 1 + 3)), by polytime, fun a => ?_⟩
  have near := abs_le.1 (abs_piDigits_sub_le (a.2 + 1))
  rw [show (1 : ℝ) / 2 ^ (a.2 + 1) = 1 / 2 ^ a.2 / 2 by rw [pow_succ, ← div_div]] at near
  push_cast
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem PReal.cos_of_bounded (hx : PReal e x) (bound : ∀ a, |x a| ≤ 8) : PReal e fun a => cos (x a) := by
  obtain ⟨q, hq, close⟩ := (hx.pull _ (ptree_ext (e := e) (ι := fun _ => ℕ))).exists_approx (ε := fun a => 1 / 2 ^ (a.2 + 1))
    (by polytime) fun _ => by positivity
  refine ⟨fun a => cosSeries (a.2 + 1) (q a), by polytime, fun a => ?_⟩
  push_cast at close
  have unit : (1 : ℝ) / 2 ^ (a.2 + 1) ≤ 1 := div_le_self zero_le_one (one_le_pow₀ one_le_two)
  have size : |(q a : ℝ)| ≤ 9 := by linarith [abs_sub_abs_le_abs_sub (q a : ℝ) (x a.1), close a, bound a.1]
  calc |cosSeries (a.2 + 1) (q a) - cos (x a.1)| ≤ 1 / 2 ^ (a.2 + 1) + 1 / 2 ^ (a.2 + 1) :=
        (abs_sub_le _ (cos (q a)) _).trans (add_le_add (abs_cosSeries_sub_le _ size) ((abs_cos_sub_cos_le ..).trans (close a)))
    _ = 1 / 2 ^ a.2 := by rw [pow_succ, ← div_div, add_halves]

/-- The cosine of an angle of `r` full turns. -/
def cosTurns (r : ℚ) : ℝ := cos (2 * π * r)

/-- The sine of that angle. -/
def sinTurns (r : ℚ) : ℝ := sin (2 * π * r)

/-- **The cosine of a rational angle can be computed in polynomial time.** Whole turns are dropped first. -/
@[ptime] protected theorem PReal.cosTurns (hr : BTime e r) : PReal e fun a => cosTurns (r a) := by
  have angle : PReal e fun a => π * (2 * (r a - ⌊r a⌋) : ℚ) := PReal.pi.mul (.ratCast (by polytime))
  refine (angle.cos_of_bounded fun a => ?_).congr fun a => ?_
  · have below : (⌊r a⌋ : ℝ) ≤ r a := by exact_mod_cast Int.floor_le (r a)
    have above : (r a : ℝ) < ⌊r a⌋ + 1 := by exact_mod_cast Int.lt_floor_add_one (r a)
    push_cast
    rw [abs_of_nonneg (mul_nonneg pi_pos.le (by linarith))]
    exact (mul_le_mul pi_le_four (d := 2) (by linarith) (by linarith) (by norm_num)).trans (by norm_num)
  · rw [cosTurns, ← cos_sub_int_mul_two_pi _ ⌊r a⌋]
    congr 1
    push_cast
    ring

@[ptime] protected theorem PReal.sinTurns (hr : BTime e r) : PReal e fun a => sinTurns (r a) := by
  refine (PReal.cosTurns (r := fun a => 1 / 4 - r a) (by polytime)).congr fun a => ?_
  rw [sinTurns, cosTurns, ← cos_pi_div_two_sub]
  congr 1
  push_cast
  ring

end EquivalenceEncryption
