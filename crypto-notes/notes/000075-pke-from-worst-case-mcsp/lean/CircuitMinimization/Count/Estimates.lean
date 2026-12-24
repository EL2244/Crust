import CircuitMinimization.Count.Logarithms
import CircuitMinimization.Identity
import CircuitMinimization.Translation

/-! # The estimates behind the count -/

noncomputable section
namespace CircuitMinimization
open Pke Filter

/-- The exponent g of the number of products is o(s/(log s)^θ) for every θ < 1/2. -/
theorem width_is_small {θ : ℝ} (lt : θ < 1 / 2) (k : ℕ) : ∀ᶠ s : ℕ in atTop, k * width s * log₂ s ^ θ ≤ s := by
  have pos : 0 < (1 / 2 - θ) / 4 := by linarith
  filter_upwards [log₂_tendsto.eventually_ge_atTop 1, log₂_tendsto.eventually (mul_log₂_le_rpow 1 pos),
    (log₂_rpow_tendsto pos).eventually_ge_atTop (k : ℝ)] with s one small large
  have log₂_pos : 0 < log₂ s := by linarith
  have nonneg : 0 ≤ log₂ (log₂ s) := Real.logb_nonneg one_lt_two one
  have root : Real.sqrt (log₂ s) = log₂ s ^ θ * (log₂ s ^ ((1 / 2 - θ) / 4)) ^ 4 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast log₂_pos.le, ← Real.rpow_add log₂_pos]
    exact congrArg _ (by push_cast; linarith)
  have floor : width s * Real.sqrt (log₂ s) ≤ s * log₂ (log₂ s) ^ 3 := (le_div_iff₀ (Real.sqrt_pos.2 log₂_pos)).1
    (Nat.floor_le (div_nonneg (by positivity) (Real.sqrt_nonneg _)))
  have e_pos := Real.rpow_pos_of_pos log₂_pos ((1 / 2 - θ) / 4)
  have p_pos := Real.rpow_pos_of_pos log₂_pos θ
  rw [root] at floor
  rw [one_mul] at small
  generalize log₂ s ^ ((1 / 2 - θ) / 4) = e at *
  refine le_of_mul_le_mul_right ?_ (pow_pos e_pos 3)
  calc _ ≤ e * width s * log₂ s ^ θ * e ^ 3 := by gcongr
    _ ≤ s * log₂ (log₂ s) ^ 3 := le_trans (le_of_eq (by ring)) floor
    _ ≤ _ := by gcongr

theorem lookups_le {s : ℕ} (one : 1 ≤ log₂ s) : lookups s ≤ 4 * log₂ s ^ 2 := by
  have above : (2 : ℝ) ^ (⌈log₂ (log₂ s)⌉₊ - 1 : ℝ) ≤ log₂ s := (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).1
    (by linarith [Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two one)])
  rw [Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_natCast, div_le_iff₀ two_pos] at above
  rw [lookups, show 4 = 2 ^ 2 from rfl, ← pow_mul, pow_mul']
  push_cast
  exact (pow_le_pow_left₀ (by positivity) above 2).trans (le_of_eq (by ring))

/-- In terms of powers of s, a description is hardly longer than s, and every z ≥ s/log s is hardly shorter. -/
theorem near_linear (k : ℝ) : ∀ᶠ s : ℕ in atTop, 4 * log₂ s ^ 2 ≤ s ∧ (∀ v : ℕ, v ≤ k * s * log₂ s → v ≤ ⌊(s : ℝ) ^ (11 / 10 : ℝ)⌋₊) ∧
    ∀ z : ℕ, s ≤ z * log₂ s → ⌊(s : ℝ) ^ (9 / 10 : ℝ)⌋₊ ≤ z := by
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [cast.eventually_gt_atTop 0, log₂_tendsto.eventually_ge_atTop 1, cast.eventually (mul_log₂_le_rpow 2 one_half_pos),
    cast.eventually (mul_log₂_le_rpow k (η := 1 / 10) (by norm_num)), cast.eventually (mul_log₂_le_rpow 1 (η := 1 / 10) (by norm_num))]
    with s pos one half tenth tenth'
  have split (a b c : ℝ) (h : a + b = c := by norm_num) : (s : ℝ) ^ a * (s : ℝ) ^ b = (s : ℝ) ^ c := by rw [← Real.rpow_add pos, h]
  refine ⟨?_, fun v short => Nat.le_floor (short.trans ?_), fun z long => (Nat.floor_mono ?_).trans (Nat.floor_natCast z).le⟩
  · have := split (1 / 2) (1 / 2) 1
    rw [Real.rpow_one] at this
    nlinarith
  · rw [← split 1 (1 / 10) (11 / 10), Real.rpow_one]
    nlinarith
  · refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos pos (1 / 10))
    rw [split (9 / 10) (1 / 10) 1, Real.rpow_one]
    exact long.trans (mul_le_mul_of_nonneg_left (by linarith) z.cast_nonneg)

/-- **The count.** Let t = 2^ℓ, ε = γ + 5η, and let s be about ℓ (log ℓ)^(1/2 - 3η). Take the overhead w = (log ℓ)^η and β = 4ℓ (log ℓ)^γ
bits of security. Then every scale z ≥ ℓ/w is above s/(log s)^(1/2 - η), so it has room for the products, and yet the level (β + ℓ) w is
far below the hardness s/(log s)^(1/2 - ε) of learning. -/
theorem the_count {γ η ε : ℝ} (γ_pos : 0 < γ) (η_pos : 0 < η) (sum : γ + 5 * η = ε) (lt : ε < 1 / 2) {r : ℕ} (root : 1 ≤ η * r) (C : ℕ) :
    ∀ᶠ ℓ : ℕ in atTop, ∃ w β : ℕ, ℓ.log2 ≤ w ^ r ∧ β ≤ ℓ ^ 2 ∧ 4 * ℓ * log₂ ℓ ^ γ ≤ β ∧
      ∀ s : ℕ, ℓ * log₂ ℓ ^ (1 / 2 - 3 * η) ≤ s → s ≤ 2 * (ℓ * log₂ ℓ ^ (1 / 2 - 3 * η)) →
        ℓ ≤ s ∧ 4 * log₂ s ^ 2 ≤ (ℓ.log2 ^ 4 : ℕ) ∧ (∀ z : ℕ, ℓ ≤ z * w → s ≤ z * log₂ s ^ (1 / 2 - η)) ∧
          (β + ℓ) * w ≤ s ∧ C * ((β + ℓ) * w) ≤ ⌊s / log₂ s ^ (1 / 2 - ε)⌋₊ := by
  filter_upwards [eventually_gt_atTop 0, log₂_tendsto.eventually_ge_atTop 8, (log₂_rpow_tendsto η_pos).eventually_ge_atTop (24 * (C + 1) : ℝ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (mul_log₂_le_rpow 5 one_pos)] with ℓ ℓ_pos large e_large small
  rw [Real.rpow_one] at small
  have one : 1 ≤ log₂ ℓ := by linarith
  have log₂_pos : 0 < log₂ ℓ := by linarith
  have ℓ_one : (1 : ℝ) ≤ ℓ := by linarith
  have range {a : ℝ} (nonneg : 0 ≤ a := by linarith) (le : a ≤ 1 := by linarith) : 1 ≤ log₂ ℓ ^ a ∧ log₂ ℓ ^ a ≤ log₂ ℓ :=
    ⟨Real.one_le_rpow one nonneg, (Real.rpow_le_rpow_of_exponent_le one le).trans (Real.rpow_one _).le⟩
  have ceil {x : ℝ} (h : 1 ≤ x) : ⌈x⌉₊ ≤ x + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have C_nonneg : (0 : ℝ) ≤ C := C.cast_nonneg
  obtain ⟨p_one, p_le⟩ := range (a := γ)
  have ℓp : (ℓ : ℝ) ≤ ℓ * log₂ ℓ ^ γ := le_mul_of_one_le_right (by linarith) p_one
  have w_le : ⌈log₂ ℓ ^ η⌉₊ ≤ 2 * log₂ ℓ ^ η := by linarith [ceil (range (a := η)).1]
  have β_le : ⌈4 * ℓ * log₂ ℓ ^ γ⌉₊ ≤ 5 * (ℓ * log₂ ℓ ^ γ) := by linarith [ceil (x := 4 * ℓ * log₂ ℓ ^ γ) (by linarith)]
  refine ⟨⌈log₂ ℓ ^ η⌉₊, ⌈4 * ℓ * log₂ ℓ ^ γ⌉₊, Nat.cast_le (α := ℝ).1 ?_, Nat.cast_le (α := ℝ).1 ?_, Nat.le_ceil _, fun s lower upper => ?_⟩
  · rw [Nat.cast_pow]
    refine (Real.log2_le_logb ℓ).trans (le_trans ?_ (pow_le_pow_left₀ (by linarith) (Nat.le_ceil _) r))
    rw [← Real.rpow_mul_natCast log₂_pos.le]
    exact (Real.rpow_one _).ge.trans (Real.rpow_le_rpow_of_exponent_le one root)
  · push_cast
    nlinarith only [β_le, p_le, small, ℓ_one]
  generalize ⌈log₂ ℓ ^ η⌉₊ = w at w_le ⊢
  generalize ⌈4 * ℓ * log₂ ℓ ^ γ⌉₊ = β at β_le ⊢
  -- The logarithms of s and ℓ agree up to a factor 2.
  obtain ⟨σ_one, σ_le⟩ := range (a := 1 / 2 - 3 * η)
  have ℓ_le : (ℓ : ℝ) ≤ s := (le_mul_of_one_le_right (by linarith) σ_one).trans lower
  have above : log₂ ℓ ≤ log₂ s := log₂_le_log₂ (by linarith) ℓ_le
  have below : log₂ s ≤ 2 * log₂ ℓ := log₂_le_of_le_sq (by linarith) (by nlinarith only [upper, σ_le, small, ℓ_one, one])
  have level : ((C + 1) * ((β + ℓ) * w) : ℕ) * log₂ s ^ (1 / 2 - ε) ≤ s := by
    have q := rpow_le_mul_rpow (a := 1 / 2 - ε) (by linarith) one_le_two below (by linarith) (by linarith)
    have sum_le : (β + ℓ : ℝ) ≤ 6 * (ℓ * log₂ ℓ ^ γ) := by linarith
    have C_le : (C + 1 : ℝ) ≤ log₂ ℓ ^ η / 24 := by linarith
    have e_nonneg := Real.rpow_nonneg log₂_pos.le η
    have p_nonneg := Real.rpow_nonneg log₂_pos.le γ
    have q_nonneg := Real.rpow_nonneg (log₂_pos.le.trans above) (1 / 2 - ε)
    rw [show 1 / 2 - 3 * η = γ + (1 / 2 - ε) + η + η by linarith, Real.rpow_add log₂_pos, Real.rpow_add log₂_pos, Real.rpow_add log₂_pos] at lower
    push_cast
    calc _ ≤ log₂ ℓ ^ η / 24 * (6 * (ℓ * log₂ ℓ ^ γ) * (2 * log₂ ℓ ^ η)) * (2 * log₂ ℓ ^ (1 / 2 - ε)) := by gcongr
      _ ≤ _ := by linarith only [lower]
  have denominator : 1 ≤ log₂ s ^ (1 / 2 - ε) := Real.one_le_rpow (by linarith) (by linarith)
  refine ⟨Nat.cast_le.1 ℓ_le, ?_, fun z scale => ?_,
    (Nat.le_mul_of_pos_left _ C.succ_pos).trans (Nat.cast_le.1 ((le_mul_of_one_le_right (Nat.cast_nonneg _) denominator).trans level)),
    (Nat.mul_le_mul_right _ C.le_succ).trans (Nat.le_floor ((le_div_iff₀ (by linarith)).2 level))⟩
  · have : 2 * log₂ s ≤ (ℓ.log2 : ℝ) ^ 2 := by nlinarith only [below, large, log₂_le_log2_succ ℓ_pos]
    push_cast
    linarith only [pow_le_pow_left₀ (by linarith) this 2]
  have scale : (ℓ : ℝ) ≤ z * (2 * log₂ ℓ ^ η) := le_trans (by exact_mod_cast scale) (mul_le_mul_of_nonneg_left w_le z.cast_nonneg)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow log₂_pos.le above (by linarith)) z.cast_nonneg)
  rw [show 1 / 2 - η = 1 / 2 - 3 * η + η + η by linarith, Real.rpow_add log₂_pos, Real.rpow_add log₂_pos]
  have four : (4 : ℝ) ≤ log₂ ℓ ^ η := by linarith
  linarith only [upper, mul_le_mul_of_nonneg_right (mul_le_mul scale four (by norm_num) (by linarith)) (zero_le_one.trans σ_one)]

/-- That many bits of security are enough. -/
theorem secure_of_bits {E : PolyTimeScheme} {γ : ℝ} {t β : ℕ} (secure : E.CcaSecure t (2 ^ β)) (nonneg : 0 ≤ γ) (le : γ ≤ 1)
    (large : 2 ≤ t.log2) (enough : 4 * t.log2 * log₂ t.log2 ^ γ ≤ β) : IsSecure E γ t := by
  have pos : 0 < t := lt_of_lt_of_le (by omega) t.log2_le_self
  have two : (2 : ℝ) ≤ t.log2 := by exact_mod_cast large
  have lower := Real.log2_le_logb t
  have upper := log₂_le_log2_succ pos
  have twice : 0 ≤ log₂ (log₂ t) := Real.logb_nonneg one_lt_two (by linarith)
  have exponent := rpow_le_mul_rpow twice one_le_two (log₂_le_of_le_sq (y := t.log2) (by linarith) (by nlinarith)) nonneg le
  have bound := Real.rpow_pos_of_pos (Nat.cast_pos.2 pos) (log₂ (log₂ t) ^ γ)
  refine secure.mono (Nat.ceil_pos.2 bound) (Nat.ceil_le.2 ?_)
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two bound, Real.logb,
    Real.log_rpow (Nat.cast_pos.2 pos), mul_div_assoc]
  exact (mul_le_mul exponent (show log₂ t ≤ 2 * t.log2 by linarith) (show 0 ≤ log₂ t by linarith)
    ((Real.rpow_nonneg twice γ).trans exponent)).trans (by linarith)

end CircuitMinimization
