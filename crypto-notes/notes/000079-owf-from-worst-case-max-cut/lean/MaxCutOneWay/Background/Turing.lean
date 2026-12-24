import MaxCutOneWay.Background.Simulation
import MerklePuzzles.Weakening

/-!
# One-way functions in the standard sense

One-wayness against our circuits and programs implies the textbook notions of the shared library, which speak of
circuits of polynomial size and of Turing machines that run in probabilistic polynomial time.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Cryptography Filter

theorem eventually_power_le {a b : ℝ} (le : a ≤ b) : ∀ᶠ n in atTop, power a n ≤ power b n :=
  (eventually_ge_atTop 1).mono fun _ one => Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 one) le

theorem power_neg (c : ℝ) (n : ℕ) : power (-c) n = 1 / power c n := by
  rw [power, power, Real.rpow_neg n.cast_nonneg, one_div]

variable {F : ∀ n, Str n → Str n} {n : ℕ → ℕ} {S : ℕ → ℝ}

theorem OneWayForPrograms.le_inv_pow (h : OneWayForPrograms n F S) {A : ∀ n, Str n → Law (Str n)} (fast : InTime n A S)
    {k : ℕ} (large : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ k ≤ S N) :
    ∀ᶠ N in atTop, |inversion (F N) (A N)| ≤ 1 / (N : ℝ) ^ k := by
  filter_upwards [h A fast, large, eventually_gt_atTop 0] with N small large pos
  rw [abs_of_nonneg (a := inversion (F N) (A N)) (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)]
  exact small.le.trans (one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.2 pos) k) large)

/-- It is enough to resist programs of one superpolynomial time. -/
theorem OneWayForPrograms.uniformlyOneWay (h : OneWayForPrograms n F S)
    (superpolynomial : ∀ c : ℕ, ∀ᶠ N in atTop, N ^ c ≤ n N) (le : ∀ᶠ N in atTop, (n N : ℝ) ≤ S N) :
    UniformlyOneWay F := by
  refine fun A ppt => negligible_def.2 fun k => ?_
  -- In the scale `n`, the length is `n ^ o(1)`,
  let _ : Scale := ⟨fun N => max N (n N), fun _ => le_max_left ..⟩
  have same : ∀ᶠ N in atTop, scale N = n N :=
    (superpolynomial 1).mono fun N le => max_eq_right ((pow_one N).ge.trans le)
  have length : Grows (fun N => N) 0 := by
    refine ⟨le_rfl, fun b pos => ?_⟩
    obtain ⟨c, large⟩ := exists_nat_gt (1 / b)
    filter_upwards [superpolynomial c, same, eventually_power_le ((div_lt_iff₀ pos).1 large).le] with N above same le
    rw [power, power, Real.rpow_one, Real.rpow_natCast_mul N.cast_nonneg, ← Nat.cast_pow] at le
    exact le.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (above.trans same.ge)) (le_of_lt pos))
  -- so the attacker is a program of time `n`.
  obtain ⟨c, M, runs⟩ := inTime_of_ppt ppt length
  refine h.le_inv_pow ⟨M, ?_⟩ ?_
  · filter_upwards [runs, same, le] with N runs same le x
    simp only [same, mul_zero, zero_add, Real.rpow_one] at runs
    exact (runs x).mono (Nat.floor_le_floor le)
  · filter_upwards [superpolynomial k, le] with N above le using le_trans (by exact_mod_cast above) le

/-- It is also enough to resist programs of every polynomial time. -/
theorem uniformlyOneWay_of_power (h : ∀ c, OneWayForPrograms id F (power c)) : UniformlyOneWay F := by
  refine fun A ppt => negligible_def.2 fun k => ?_
  let _ := Scale.polynomial
  obtain ⟨c, fast⟩ := inTime_of_ppt ppt Grows.length
  exact (h (max (c * 1 + 1) k)).le_inv_pow (fast.of_le (eventually_power_le (le_max_left ..)))
    ((eventually_power_le (le_max_right (c * 1 + 1) k)).mono fun N le => (Real.rpow_natCast ..).ge.trans le)

/-- The same for circuits. -/
theorem polynomially_oneWay_of_power (h : ∀ c, OneWayForCircuits F (power c)) : Polynomially fun n => OneWay (F n) :=
  fun c => (h c).mono fun n secure g small => by
    rw [power, Real.rpow_natCast, ← Nat.cast_pow] at secure
    have circuit := inSize_resize (X := Str n) (Y := Str n) small le_rfl
    simp only [resize_self] at circuit
    exact (secure _ circuit).le

end MaxCutOneWay
