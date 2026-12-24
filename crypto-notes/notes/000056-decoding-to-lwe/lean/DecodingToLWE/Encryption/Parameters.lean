import DecodingToLWE.Statements
import Shared.LinearAlgebra.GrowthTactic

/-! # The parameters of Theorem 12.4

What its conditions give for all large `n`. -/

noncomputable section
namespace DecodingToLWE
open Filter Real

/-- The conditions of Theorem 12.4 at one dimension `n`, where the modulus is `q`. -/
structure Scheme.Sizes (ε : ℝ) (n q w l : ℕ) (s : ℝ) : Prop where
  pos : 0 < ε
  large : 4 ≤ n
  modulus : q ≤ (n : ℝ) ^ (1 / 2 - ε)
  weight : (n : ℝ) ^ ε ≤ w
  width : logb 2 n ≤ s
  room : 8 * w * s * logb 2 n ≤ q
  message : 4 * l ≤ w

theorem SchemeParameters.sizes (p : SchemeParameters) :
    ∃ ε > 0, ∀ᶠ n : ℕ in atTop, Scheme.Sizes ε n (2 ^ p.J n) (p.w n) (p.l n) (p.s n) := by
  obtain ⟨ε, pos, admissible⟩ := p.admissible
  refine ⟨ε, pos, ?_⟩
  filter_upwards [admissible, eventually_ge_atTop 4] with n ⟨modulus, weight, width, room, message⟩ large
  exact ⟨pos, large, by rwa [Nat.cast_pow], weight, width, by rwa [Nat.cast_pow], message⟩

namespace Scheme.Sizes
variable {ε s : ℝ} {n q w l : ℕ} (h : Sizes ε n q w l s)
include h

theorem one_le_dimension : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (le_trans (by omega) h.large)

theorem two_le_log : 2 ≤ logb 2 n := by
  have : (4 : ℝ) ≤ n := by exact_mod_cast h.large
  exact (le_logb_iff_rpow_le one_lt_two (by linarith)).2 (by rw [rpow_two]; linarith)

theorem two_le_width : 2 ≤ s := h.two_le_log.trans h.width

theorem weight_pos : 0 < w := Nat.one_le_cast.1 ((one_le_rpow h.one_le_dimension h.pos.le).trans h.weight)

theorem weight_le_modulus : 2 * w ≤ q := by
  have one : 1 ≤ s * logb 2 n := one_le_mul_of_one_le_of_one_le (one_le_two.trans h.two_le_width) (one_le_two.trans h.two_le_log)
  have : 2 * (w : ℝ) ≤ q := by
    linarith [mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α := ℝ) w), h.room, Nat.cast_nonneg (α := ℝ) w]
  exact_mod_cast this

theorem two_le_modulus : 2 ≤ q := le_trans (Nat.le_mul_of_pos_right 2 h.weight_pos) h.weight_le_modulus

theorem modulus_sq_le : q * q ≤ n := by
  have one := h.one_le_dimension
  have : (q : ℝ) * q ≤ n :=
    calc _ ≤ (n : ℝ) ^ (1 / 2 - ε) * n ^ (1 / 2 - ε) := mul_self_le_mul_self q.cast_nonneg h.modulus
      _ ≤ n ^ (1 : ℝ) := by rw [← rpow_add (by linarith)]; exact rpow_le_rpow_of_exponent_le one (by linarith [h.pos])
      _ = n := rpow_one _
  exact_mod_cast this

/-- The dimension bounds the other parameters. -/
theorem le_dimension : 2 ≤ n ∧ q ≤ n ∧ w ≤ n ∧ l ≤ n := by
  have := (Nat.le_mul_self q).trans h.modulus_sq_le
  have := h.weight_le_modulus
  have := h.message
  have := h.large
  omega

/-- The message is short enough for Theorem 6.4 (b). -/
theorem message_le : l ≤ (n : ℝ) ^ (1 - ε) :=
  calc (l : ℝ) ≤ q := Nat.cast_le.2 (by have := h.weight_le_modulus; have := h.message; omega)
    _ ≤ _ := h.modulus.trans (rpow_le_rpow_of_exponent_le h.one_le_dimension (by linarith))

/-- The modulus is larger than the noise in decryption by a factor of about log n. -/
theorem room_for_noise : (logb 2 n / 2) ^ 2 ≤ (q : ℝ) ^ 2 / (64 * w * (s * √w) ^ 2) := by
  have log_pos : 0 < logb 2 n := two_pos.trans_le h.two_le_log
  have width_pos : 0 < s := two_pos.trans_le h.two_le_width
  have weight_pos : (0 : ℝ) < w := Nat.cast_pos.2 h.weight_pos
  rw [mul_pow, sq_sqrt weight_pos.le, le_div_iff₀ (by positivity)]
  linarith [pow_le_pow_left₀ (by positivity) h.room 2, sq_nonneg (w * s * logb 2 n)]

end Scheme.Sizes

/-- The Gaussian estimates leave errors of the order exp(-log² n), and polynomially many of these are negligible. -/
theorem Scheme.eventually_negligible (a c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : ℕ) (x : ℝ), F ≤ n ^ a → (logb 2 n / 2) ^ 2 ≤ x → F * (2 * exp (-x)) ≤ 1 / (n ^ c : ℕ) := by
  have small : ∀ᶠ n : ℕ in atTop, (n ^ a : ℕ) * (2 * exp (-(logb 2 n / 2) ^ 2)) ≤ 1 / (n ^ c : ℕ) := by growth
  filter_upwards [small] with n small F x few wide
  exact le_trans (by gcongr) small

/-- The weight exceeds every multiple of log n. -/
theorem Scheme.eventually_heavy {ε : ℝ} (pos : 0 < ε) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, (n : ℝ) ^ ε ≤ w → n ^ c ≤ 2 ^ w := by
  have slow : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c ≤ 2 ^ (n : ℝ) ^ ε := by growth
  filter_upwards [slow] with n slow w weight
  exact_mod_cast slow.trans (rpow_le_rpow_of_exponent_le one_le_two weight)

end DecodingToLWE
