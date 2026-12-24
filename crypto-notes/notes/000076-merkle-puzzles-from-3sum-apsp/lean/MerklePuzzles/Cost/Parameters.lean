import MerklePuzzles.Cost.Numbers
import MerklePuzzles.Definitions.Construction.Parameters

/-!
# The parameters have the intended sizes, and every model can compute them

This matters for programs, which get no advice: the parties and the reduction have to find the parameters from `N`.
-/

noncomputable section
namespace MerklePuzzles
open Filter

/-! ## Bounds -/

theorem lt_pow_digitCount {b : ℕ} (base : 2 ≤ b) (n : ℕ) : n < b ^ digitCount b n := Nat.lt_pow_succ_log_self base n

theorem pow_digitCount_le (b : ℕ) {n : ℕ} (pos : 0 < n) : b ^ digitCount b n ≤ n * b :=
  Nat.mul_le_mul_right b (Nat.pow_log_le_self b pos.ne')

theorem approxSqrt_bounds {n : ℕ} (pos : 0 < n) :
    4 * n < approxSqrt n * approxSqrt n ∧ approxSqrt n * approxSqrt n ≤ 16 * n := by
  have := lt_pow_digitCount (b := 4) (by decide) n
  have := pow_digitCount_le 4 pos
  rw [approxSqrt, ← mul_pow, show 2 * 2 = 4 from rfl]
  omega

section
variable {σ : ℚ} (nonneg : (0 : ℝ) ≤ σ)

private theorem cast_approxPow (n : ℕ) :
    (approxPow n σ : ℝ) = 2 ^ ((⌊(σ * digitCount 2 n : ℝ)⌋₊ + 1 : ℝ)) := by
  rw [approxPow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_succ]

private theorem two_pow_rpow (k : ℕ) : ((2 ^ k : ℕ) : ℝ) ^ (σ : ℝ) = 2 ^ (σ * k : ℝ) := by
  rw [mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

include nonneg

theorem rpow_le_approxPow (n : ℕ) : (n : ℝ) ^ (σ : ℝ) ≤ approxPow n σ :=
  calc (n : ℝ) ^ (σ : ℝ) ≤ ((2 ^ digitCount 2 n : ℕ) : ℝ) ^ (σ : ℝ) :=
        Real.rpow_le_rpow n.cast_nonneg (Nat.cast_le.2 (lt_pow_digitCount le_rfl n).le) nonneg
    _ ≤ approxPow n σ := by
        rw [two_pow_rpow, cast_approxPow]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.lt_floor_add_one _).le

theorem approxPow_le {n : ℕ} (pos : 0 < n) : (approxPow n σ : ℝ) ≤ 2 * 2 ^ (σ : ℝ) * (n : ℝ) ^ (σ : ℝ) :=
  calc (approxPow n σ : ℝ) ≤ 2 ^ (σ * digitCount 2 n + 1 : ℝ) := by
        rw [cast_approxPow]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two
          (add_le_add (Nat.floor_le (mul_nonneg nonneg (Nat.cast_nonneg _))) le_rfl)
    _ = ((2 ^ digitCount 2 n : ℕ) : ℝ) ^ (σ : ℝ) * 2 := by rw [two_pow_rpow, Real.rpow_add two_pos, Real.rpow_one]
    _ ≤ ((n * 2 : ℕ) : ℝ) ^ (σ : ℝ) * 2 := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (pow_digitCount_le 2 pos)) nonneg) zero_le_two
    _ = _ := by rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow n.cast_nonneg zero_le_two]; ring

end

theorem le_leastPrime (n : ℕ) : n ≤ leastPrime n := (Nat.find_spec (Nat.exists_infinite_primes n)).1

/-- Bertrand's postulate. -/
theorem leastPrime_le (n : ℕ) : leastPrime n ≤ 2 * (n + 1) :=
  let ⟨_, prime, lt, le⟩ := Nat.exists_prime_lt_and_le_two_mul (n + 1) n.succ_ne_zero
  (Nat.find_min' _ ⟨by omega, prime⟩).trans le

/-! ## Exponents -/

variable [Scale] {b m : ℕ → ℕ} {a x : ℝ} {σ : ℚ}

instance [Grows m a] : Small fun N => digitCount (b N) (m N) :=
  inferInstanceAs (Small fun N => Nat.log (b N) (m N) + 1)

/-- Rounding up to a power of a small base does not change the exponent. -/
theorem Grows.round_up (b : ℕ → ℕ) [Small b] (h : Grows m a) : Grows (fun N => b N ^ digitCount (b N) (m N)) a := by
  have := h.nonneg
  refine Grows.of_le (g := fun N => (m N + 1) * b N) Grows.infer fun N => ?_
  rcases Nat.eq_zero_or_pos (m N) with zero | pos
  · simp [zero, digitCount]
  · exact (pow_digitCount_le _ pos).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem grows_approxPow (nonneg : (0 : ℝ) ≤ σ) : Grows (fun N => approxPow (scale N) σ) σ :=
  ⟨nonneg, fun _ lt => by
    filter_upwards [eventually_mul_rpow_le (2 * 2 ^ (σ : ℝ)) lt, eventually_le_scale 1] with N absorbs pos
    exact (approxPow_le nonneg pos).trans absorbs⟩

theorem Grows.of_square (h : Grows (fun N => m N * m N) (2 * a)) : Grows m a :=
  ⟨by linarith [h.nonneg], fun b lt => (h.le (b * (2 : ℕ)) (by push_cast; linarith)).mono fun N le => by
    rw [Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast, Nat.cast_mul, ← pow_two] at le
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) le⟩

theorem grows_approxSqrt (h : Grows m (2 * a)) (pos : ∀ N, 0 < m N) : Grows (fun N => approxSqrt (m N)) a :=
  .of_square (.of_le (g := fun N => 16 * m N) .infer fun N => (approxSqrt_bounds (pos N)).2)

/-- Dividing by a number that is at least `n ^ x`. -/
theorem Grows.div_of_rpow_le (h : Grows m a) (le : x ≤ a) (long : ∀ᶠ N in atTop, (Scale.scale N : ℝ) ^ x ≤ b N) :
    Grows (fun N => m N / b N) (a - x) := by
  refine ⟨by linarith, fun c lt => ?_⟩
  filter_upwards [h.le (c + x) (by linarith), long, eventually_one_le_scale] with N bound long one
  rw [Real.rpow_add (by linarith)] at bound
  refine le_of_mul_le_mul_right (le_trans ?_ bound) (Real.rpow_pos_of_pos (by linarith) _)
  exact (mul_le_mul_of_nonneg_left long (Nat.cast_nonneg _)).trans (by exact_mod_cast Nat.div_mul_le_self (m N) (b N))

/-! ## Computing them -/

variable [Model]

theorem param_digitCount (b m : ℕ → ℕ) [Param b] [Param m] (base : ∀ N, 2 ≤ b N) :
    Param fun N => digitCount (b N) (m N) :=
  have := Param.log (m := m) base
  inferInstanceAs (Param fun N => Nat.log (b N) (m N) + 1)

/-- The exponent is rational, so the rounding is a division of integers. -/
theorem param_approxPow (nonneg : (0 : ℝ) ≤ σ) : Param fun N => approxPow (scale N) σ := by
  obtain ⟨k, numerator⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (Rat.cast_nonneg.1 nonneg))
  have : Param fun N => ⌊(σ * logScale N : ℝ)⌋₊ := .of_eq (fun N => k * logScale N / σ.den) fun N => by
    rw [← Nat.floor_div_eq_div (K := ℝ), Rat.cast_def, numerator, Nat.cast_mul, Int.cast_natCast, div_mul_eq_mul_div]
  exact Param.pow (m := fun _ => 2) (k := fun N => ⌊(σ * logScale N : ℝ)⌋₊ + 1) (grows_approxPow nonneg).poly

theorem param_approxSqrt (m : ℕ → ℕ) [h : Param m] (pos : ∀ N, 0 < m N) : Param fun N => approxSqrt (m N) := by
  obtain ⟨a, grows⟩ := h.poly
  have := param_digitCount (fun _ => 4) m fun _ => by decide
  exact Param.pow (m := fun _ => 2) (k := fun N => digitCount 4 (m N) + 1)
    (grows_approxSqrt (a := a / 2) grows.mono pos).poly

instance [Small m] : Small fun N => leastPrime (m N) := .of_le (fun N => 2 * (m N + 1)) fun _ => leastPrime_le _

/-- A small prime is found by trial division. -/
instance [Param m] [Small m] : Param fun N => leastPrime (m N) := by
  refine .least (fun N => 2 * (m N + 1))
    (fun N p => m N ≤ p.val ∧ 2 ≤ p.val ∧ ∀ r : Fin (2 * (m N + 1)), r.val < p.val → p.val % r.val = 0 → r.val = 1)
    (fun _ => leastPrime_le _) fun N i => ⟨fun le => ?_, fun ⟨p, le, large, two, prime⟩ => ?_⟩
  · obtain ⟨two, prime⟩ := Nat.prime_def_lt.1 (Fact.out : (leastPrime (m N)).Prime)
    exact ⟨⟨_, le.trans_lt i.2⟩, le, le_leastPrime _, two, fun r lt dvd => prime r lt (Nat.dvd_of_mod_eq_zero dvd)⟩
  · exact le_trans (Nat.find_min' _ ⟨large, Nat.prime_def_lt.2
      ⟨two, fun r lt dvd => prime ⟨r, lt.trans p.2⟩ lt (Nat.mod_eq_zero_of_dvd dvd)⟩⟩) le

end MerklePuzzles
