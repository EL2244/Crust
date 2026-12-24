import EitherKEM.Numbers.Levels
/-!
# The small terms

Let θ be the claimed bound: the chance γ of key search for a classical attacker, and `√γ` for a quantum one. Apart from
the terms for solving LWE, everything in Theorems 10.4 and 11.5 is a small fraction of θ.
-/
noncomputable section
namespace EitherKEM.Numbers
variable {L : Level} {u : Usage} {θ : ℝ} {J : ℕ}
set_option exponentiation.threshold 400

/-- The attacker makes too few queries for the small terms to matter beside θ. -/
structure FewQueries (L : Level) (u : Usage) (θ : ℝ) : Prop where
  allowance : 2 ^ 60 ≤ 2 ^ L.shannon.lam * θ
  queries : 2 ^ 15 * (u.N + u.Nd + u.Q : ℝ) ≤ 2 ^ L.shannon.lam * θ
  rounds : 2 ^ 9 * (u.Δ * u.Q : ℝ) ≤ 2 ^ L.shannon.lam * θ ^ 2

theorem two_pow_mul_le {lam n : ℕ} (k : ℕ) (h : lam + k ≤ n) : (2 : ℝ) ^ lam * (1 / 2 ^ n) ≤ 1 / 2 ^ k := by
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two h

/-- At most `K * a` tries, each with a chance of at most `b / K`. -/
private theorem tries_mul_le {K n p a b : ℝ} (pos : 0 < K) (tries : n ≤ K * a) (chance : K * p ≤ b)
    (hn : 0 ≤ n := by positivity) (hb : 0 ≤ b := by positivity) : n * p ≤ a * b := by
  refine le_of_mul_le_mul_left ?_ pos
  linarith [mul_le_mul_of_nonneg_left chance hn, mul_le_mul_of_nonneg_right tries hb]

namespace FewQueries
variable (few : FewQueries L u θ)
include few

theorem nonneg : 0 ≤ θ :=
  le_of_mul_le_mul_left (a := (2 : ℝ) ^ L.shannon.lam) (by linarith [few.allowance]) (by positivity)

theorem notices_le {p : ℝ} (c : ℝ) (rare : 2 ^ L.shannon.lam * p ≤ c ^ 2) (hc : 0 ≤ c := by positivity) :
    u.notices p ≤ θ * (c ^ 2 / 2 ^ 13 + c / 4) := by
  have nonneg := few.nonneg
  have linear := tries_mul_le (by positivity) few.queries rare
  have square := tries_mul_le (by positivity) few.rounds rare
  have root : √(32 * u.Δ * u.Q * p) ≤ θ * c / 4 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  rw [Usage.notices]
  linarith

theorem notices_le_classical (classical : u.Δ = 0) {p : ℝ} (rare : 2 ^ L.shannon.lam * p ≤ (1 / 32) ^ 2) :
    u.notices p ≤ θ / 2 ^ 23 := by
  have linear := tries_mul_le (by positivity) few.queries rare
  simp only [Usage.notices, classical, Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero]
  linarith

variable (listed : L ∈ levels) (most : J ≤ 2 ^ 20)
include listed most

/-- Joining the components costs next to nothing beyond the factor 2. -/
theorem combinerError_le {δ : ℝ} (failures : 2 ^ L.shannon.lam * δ ≤ 2 ^ 9) : u.combinerError L.κ J δ ≤ θ / 1000 := by
  obtain ⟨level, key, -⟩ := lengths L listed
  have most : (J : ℝ) ≤ 2 ^ 20 := by exact_mod_cast most
  have times {p b : ℝ} (h : 2 ^ L.shannon.lam * p ≤ b) (hb : 0 ≤ b) : 2 ^ L.shannon.lam * (J * p) ≤ 2 ^ 20 * b := by
    linarith [mul_le_mul_of_nonneg_left h J.cast_nonneg, mul_le_mul_of_nonneg_right most hb]
  have ε : (2 : ℝ) ^ L.shannon.lam * (1 / 2 ^ L.κ + 1 / 2 ^ 320) ≤ 1 / 2 ^ 46 := by
    linarith [two_pow_mul_le 48 key, two_pow_mul_le 48 (show L.shannon.lam + 48 ≤ 320 by omega)]
  have coincidence := times ε (by positivity)
  have failure := tries_mul_le (by positivity) few.allowance (times failures (by positivity))
  have collision := tries_mul_le (by positivity) few.allowance (times coincidence (by positivity))
  have second := few.notices_le (1 / 2 ^ 13) (coincidence.trans (by norm_num))
  simp only [Usage.combinerError]
  linarith [few.nonneg]

/-- What remains of Theorem 11.5, with `ω² = Φ Trun / W`. Guessing a message hardly matters. -/
theorem lweBound_le (W : ℕ) :
    let ω2 := L.Φ J * L.Trun u J / W
    L.lweBound u J W ≤ 1.001 * ω2 + √(8 * u.Δ * ω2) + 4 * u.notices L.δ₂ + θ / 5000 := by
  intro ω2
  obtain ⟨level, -, message⟩ := lengths L listed
  have nonneg := few.nonneg
  have ρ := L.lwe.ρ_nonneg
  have Φ := Φ_nonneg (J := J) listed
  have most : (J : ℝ) ≤ 2 ^ 20 := by exact_mod_cast most
  obtain ⟨α, hα, small⟩ : ∃ α, √(4 * L.lwe.ρ ^ L.lwe.ℓ * J / 2 ^ L.lwe.m) = α ∧
      2 ^ L.shannon.lam * α ^ 2 ≤ 4 * 8 * 2 ^ 20 * (1 / 2 ^ 105) := by
    refine ⟨_, rfl, ?_⟩
    have := ρ_pow_le listed
    have := two_pow_mul_le 105 message
    rw [Real.sq_sqrt (by positivity), div_eq_mul_one_div, mul_left_comm]
    gcongr 4 * ?_ * ?_ * ?_
  have guesses : (α * √(u.N + u.Nd + u.Q)) ^ 2 ≤ θ / 2 ^ 95 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [tries_mul_le (by positivity) few.queries small]
  have grover : √(8 * u.Δ) * (α * √u.Q) ≤ θ / 2 ^ 43 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith [tries_mul_le (by positivity) few.rounds small]
  have seeds := few.notices_le (1 / 2 ^ 14)
    ((two_pow_mul_le 28 (show L.shannon.lam + 28 ≤ 300 by omega)).trans (by norm_num))
  have salts : 2 ^ 60 * (1 / 2 ^ 272) ≤ θ * (1 / 2 ^ 0) :=
    tries_mul_le (by positivity) few.allowance (two_pow_mul_le 0 level)
  have square : √ω2 ^ 2 = ω2 := Real.sq_sqrt (by positivity)
  simp only [Level.lweBound, hα]
  rw [Real.sqrt_mul (by positivity) ω2]
  change (_ + √ω2) ^ 2 + _ * (_ + √ω2) + _ + _ + _ ≤ _
  linarith [sq_nonneg (1000 * (α * √(u.N + u.Nd + u.Q)) - √ω2)]

end FewQueries
end EitherKEM.Numbers
