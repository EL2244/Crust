import OneHardCode.Rules.Scale
import OneHardCode.Objects.MinRank
import Shared.LinearAlgebra.GrowthTactic

/-!
# From inequalities at one size to polynomial hardness

In Steps 3 and 4 every size is a constant power of `t = 2 ^ s`, and every statistical error is at most `2 ^ (-t)`. The tactic
`powers` compares such sizes, here and in `RandomCodes` and `WorstCase`. (The folder `Hinting` has a cruder one of the same name.)
-/

noncomputable section
namespace OneHardCode
open Filter

/-- `t` is large, and `ε` lies between `2 ^ (-t)` and about `t ^ (-N)`. -/
structure Scale (t N : ℕ) (ε : ℝ) : Prop where
  large : 16 ≤ t
  lower : 1 / 2 ^ t ≤ ε
  upper : (t ^ N : ℕ) * ε ≤ 1 / 8

theorem Scale.of_large {t : ℕ} (h : 16 ≤ t) : Scale t 0 (1 / 2 ^ 3) :=
  ⟨h, one_div_pow_le_one_div_pow_of_le one_le_two (by omega), by norm_num⟩

namespace Scale
variable {t N a b : ℕ} {ε : ℝ} (h : Scale t N ε)
include h

theorem pos : 0 < t := lt_of_lt_of_le (by norm_num) h.large
theorem nonneg : 0 ≤ ε := le_trans (by positivity) h.lower
theorem le (le : a ≤ b := by omega) : t ^ a ≤ t ^ b := Nat.pow_le_pow_right h.pos le
theorem lt (lt : a < b := by omega) : 16 * t ^ a ≤ t ^ b := (Nat.mul_le_mul_right _ h.large).trans (pow_succ' t a ▸ h.le lt)
theorem small (pos : 0 < a := by omega) : 1 / 2 ^ t ^ a ≤ ε :=
  (one_div_pow_le_one_div_pow_of_le one_le_two (Nat.le_self_pow pos.ne' t)).trans h.lower
theorem tiny (pos : 0 < a := by omega) : ((t ^ N : ℕ) * (1 / 2 ^ t ^ a) : ℝ) ≤ 1 / 8 :=
  (mul_le_mul_of_nonneg_left (h.small pos) (Nat.cast_nonneg _)).trans h.upper

/-- `x ≤ c t ^ e`. -/
def Below (_ : Scale t N ε) (x c e : ℕ) : Prop := x ≤ c * t ^ e

variable {x y c c' : ℕ}

theorem below_base : h.Below t 1 1 := by simp [Below]
theorem below_pow : h.Below (t ^ a) 1 a := by simp [Below]
theorem below_of_le (le : x ≤ t ^ a) : h.Below x 1 a := by simpa [Below]
theorem below_of_le_base (le : x ≤ t) : h.Below x 1 1 := by simpa [Below]
theorem below_const : h.Below c c 0 := by simp [Below]
theorem below_add (hx : h.Below x c a) (hy : h.Below y c' b) : h.Below (x + y) (c + c') (max a b) :=
  (Nat.add_le_add (le_trans hx (Nat.mul_le_mul_left _ h.le)) (le_trans hy (Nat.mul_le_mul_left _ h.le))).trans_eq
    (add_mul c c' (t ^ max a b)).symm
theorem below_mul (hx : h.Below x c a) (hy : h.Below y c' b) : h.Below (x * y) (c * c') (a + b) :=
  (Nat.mul_le_mul hx hy).trans_eq (by ring)
theorem below_sq (hx : h.Below x c a) : h.Below (x ^ 2) (c * c) (a + a) := sq x ▸ h.below_mul hx hx
theorem mul_eq_pow (hx : x = t ^ a) (hy : y = t ^ b) : x * y = t ^ (a + b) := by rw [hx, hy, pow_add]
theorem sq_eq_pow (hx : x = t ^ a) : x ^ 2 = t ^ (a + a) := sq x ▸ h.mul_eq_pow hx hx
theorem le_of_below (hx : h.Below x c a) (hy : y = t ^ b) (less : c ≤ 16 ∧ a < b ∨ c ≤ 1 ∧ a ≤ b) : x ≤ y := by
  rcases less with ⟨hc, less⟩ | ⟨hc, less⟩ <;> refine hy ▸ le_trans hx ((Nat.mul_le_mul_right _ hc).trans ?_)
  exacts [h.lt less, (one_mul _).trans_le (h.le less)]

end Scale

scoped syntax "bound_by_power " term : tactic
scoped syntax "equals_power " term : tactic
macro_rules | `(tactic| bound_by_power $h) => `(tactic| first
  | exact Scale.below_base $h | exact Scale.below_pow $h | (apply Scale.below_of_le $h; assumption)
  | (apply Scale.below_of_le_base $h; assumption)
  | (apply Scale.below_add $h; (· bound_by_power $h); bound_by_power $h)
  | (apply Scale.below_mul $h; (· bound_by_power $h); bound_by_power $h)
  | (apply Scale.below_sq $h; bound_by_power $h) | exact Scale.below_const $h)
macro_rules | `(tactic| equals_power $h) => `(tactic| first
  | exact Eq.refl _ | exact (pow_one _).symm | (apply Scale.mul_eq_pow $h; (· equals_power $h); equals_power $h)
  | (apply Scale.sq_eq_pow $h; equals_power $h))

/-- For `h : Scale t N ε`, bounds a polynomial in `t` by a product of powers of `t`, by comparing the exponents. -/
scoped macro "powers " h:term : tactic => `(tactic| focus
  (try simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_sum, Fintype.card_option])
  apply Scale.le_of_below $h
  · with_reducible bound_by_power $h
  · with_reducible equals_power $h
  omega)

example {t N a j : ℕ} {ε : ℝ} (h : Scale t N ε) (le : j ≤ t ^ a) :
    2 * (Fintype.card (Fin (t ^ a)) * j + t + 1) ≤ t * (t ^ (a + 1)) ^ 2 := by powers h

variable {P₁ P₂ P₃ Q : ℕ → ℝ → Prop}

/-- A reduction from three problems. The function `F` gives the new advantage in terms of the old one. -/
theorem Negligibly.reduce₃ (h₁ : Negligibly P₁) (h₂ : Negligibly P₂) (h₃ : Negligibly P₃) (N : ℕ) (F : ℝ → ℝ → ℝ)
    (hF : ∀ n ε : ℕ → ℝ, Feasible n → Negl ε → Negl fun s => F (n s) (ε s))
    (H : ∀ᶠ s in atTop, ∀ ε, Scale (2 ^ s) N ε → ∀ ε₁ ≤ ε, P₁ s ε₁ → ∀ ε₂ ≤ ε, P₂ s ε₂ → ∀ ε₃ ≤ ε, P₃ s ε₃ →
      Q s (F ((2 ^ s) ^ N : ℕ) ε)) : Negligibly Q := by
  obtain ⟨ε₁, n₁, h₁⟩ := h₁
  obtain ⟨ε₂, n₂, h₂⟩ := h₂
  obtain ⟨ε₃, n₃, h₃⟩ := h₃
  have small := ((n₁.abs.add n₂.abs).add n₃.abs).add (.inv_two_pow (l := (2 ^ ·)) fun c => by growth)
  have size : Feasible fun s => ((2 ^ s) ^ N : ℕ) := by push_cast; feasible
  refine ⟨_, hF _ _ size small, ?_⟩
  filter_upwards [H, h₁, h₂, h₃, eventually_ge_atTop 4, ((small.feasible_mul size).feasible_mul (.const 8)).le 0]
    with s H h₁ h₂ h₃ large upper
  have : (0 : ℝ) ≤ 1 / 2 ^ 2 ^ s := by positivity
  have := abs_nonneg (ε₁ s)
  have := abs_nonneg (ε₂ s)
  have := abs_nonneg (ε₃ s)
  rw [zero_mul, pow_zero, div_one] at upper
  exact H _ ⟨Nat.pow_le_pow_right two_pos large, by linarith, by linarith⟩ _ (by linarith [le_abs_self (ε₁ s)]) h₁
    _ (by linarith [le_abs_self (ε₂ s)]) h₂ _ (by linarith [le_abs_self (ε₃ s)]) h₃

theorem Negligibly.reduce₂ (h₁ : Negligibly P₁) (h₂ : Negligibly P₂) (N : ℕ) (F : ℝ → ℝ → ℝ)
    (hF : ∀ n ε : ℕ → ℝ, Feasible n → Negl ε → Negl fun s => F (n s) (ε s))
    (H : ∀ᶠ s in atTop, ∀ ε, Scale (2 ^ s) N ε → ∀ ε₁ ≤ ε, P₁ s ε₁ → ∀ ε₂ ≤ ε, P₂ s ε₂ → Q s (F ((2 ^ s) ^ N : ℕ) ε)) :
    Negligibly Q :=
  h₁.reduce₃ h₂ h₂ N F hF (H.mono fun _ H ε scale ε₁ le₁ h₁ ε₂ le₂ h₂ _ _ _ => H ε scale ε₁ le₁ h₁ ε₂ le₂ h₂)

theorem Negligibly.reduce (h₁ : Negligibly P₁) (N : ℕ) (F : ℝ → ℝ → ℝ)
    (hF : ∀ n ε : ℕ → ℝ, Feasible n → Negl ε → Negl fun s => F (n s) (ε s))
    (H : ∀ᶠ s in atTop, ∀ ε, Scale (2 ^ s) N ε → ∀ ε₁ ≤ ε, P₁ s ε₁ → Q s (F ((2 ^ s) ^ N : ℕ) ε)) : Negligibly Q :=
  h₁.reduce₂ h₁ N F hF (H.mono fun _ H ε scale ε₁ le₁ h₁ _ _ _ => H ε scale ε₁ le₁ h₁)

open Fintype in
/-- Support learning is polynomially hard. The sizes are given by bounds that are powers of `t = 2 ^ s`. -/
theorem MinRankIsHard.powers (h : MinRankIsHard) (C : ℕ) : Negligibly fun s ε =>
    ∀ (m b K r v : Type) [Fintype m] [Fintype b] [Fintype K] [Fintype r] [Fintype v],
      card m ≤ (2 ^ s) ^ C → card b ≤ (2 ^ s) ^ C → card K ≤ (2 ^ s) ^ C → card v ≤ (2 ^ s) ^ C →
      2 ^ s ≤ card r → 2 * card r ≤ card m →
      2 ^ s * card m * card v ≤ card K * card r → 2 ^ s * card m * card b ≤ card K * card r ^ 2 → SupportLearning m b K r v ε := by
  obtain ⟨e, pos, h⟩ := h
  refine ⟨beyondPolynomial e, negl_iff.2 fun c => ?_, (h C).mono fun s h => by simpa only [← pow_mul, mul_comm s] using h⟩
  have : ∀ᶠ s : ℕ in atTop, (c * s : ℝ) ≤ (s : ℝ) ^ (1 + e) := by growth
  refine this.mono fun s le => ?_
  rw [beyondPolynomial, abs_of_pos (by positivity), one_div, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)

end OneHardCode
