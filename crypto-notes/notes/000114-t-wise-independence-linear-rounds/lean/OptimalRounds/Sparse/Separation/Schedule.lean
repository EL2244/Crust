import Mathlib

/-!
# The stages take `O(t + log m)` rounds in all

This file is arithmetic only. Stage `h` divides the missing entropy by `Δ`, from about `t m / Δ ^ (h - 1)`. Each of its
steps takes `2 h + 3` rounds and gains about `(3 / 2) ^ h m / Δ ^ h`. So it needs `O(1 + (2 / 3) ^ h t)` steps, and the
sum over `h` converges.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Filter

/-- The order of the entropy that one step of stage `h` gains: `(3 / 2) ^ h` for each of `m / Δ ^ h` words. -/
def gain (m Δ h : ℕ) : ℝ := (3 / 2 / Δ) ^ h * m

theorem gain_anti {m Δ h h' : ℕ} (hΔ : 2 ≤ Δ) (le : h ≤ h') : gain m Δ h' ≤ gain m Δ h := by
  have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ (by linarith) (by linarith)) le) (Nat.cast_nonneg m)

theorem le_gain {m Δ h : ℕ} (hΔ : 2 ≤ Δ) (room : Δ ^ h * Δ ^ h ≤ m) : h ≤ gain m Δ h := by
  have : 0 < Δ := by omega
  rw [gain, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (le_mul_of_one_le_left (Nat.cast_nonneg m) (one_le_pow₀ (by norm_num)))
  exact_mod_cast (Nat.mul_le_mul_right _ (Nat.lt_pow_self hΔ).le).trans room

/-- Read `P r δ` as "after `r` rounds, at most `δ` is missing". Run the stages from `h₀` up to `last`. -/
theorem schedule {B γ : ℝ} {Δ : ℕ} (hB : 0 < B) (hγ : 0 < γ) (hΔ : 0 < Δ) (h₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℕ → ℝ → Prop) (m t last : ℕ), h₀ < last →
      (∀ r δ δ', P r δ → δ ≤ δ' → P r δ') → P 0 (B * (t * m)) →
      (∀ h, h₀ ≤ h → h < last → ∀ r δ, P r δ →
        P (r + (2 * h + 3)) (max (B * (m + t * m / Δ ^ h)) (δ - γ * gain m Δ h))) →
      ∃ r : ℕ, r ≤ C * (t + last ^ 2) ∧ P r (C * (m + t * m / Δ ^ last)) := by
  obtain ⟨K, K_pos, hK⟩ : ∃ K, 0 < K ∧ K * γ = B * Δ ^ h₀ + B * Δ := ⟨_, by positivity, div_mul_cancel₀ _ hγ.ne'⟩
  refine ⟨K * (6 * h₀ + 21) + 3 + B + K * γ, by positivity, fun P m t last lt mono start step => ?_⟩
  -- One stage.
  have stage (h) (ge : h₀ ≤ h) (lt : h < last) (r) (before : P r (B * m + K * γ * (t * m / Δ ^ h))) :
      P (r + ⌈K * t * (2 / 3) ^ h⌉₊ * (2 * h + 3)) (B * (m + t * m / Δ ^ h)) := by
    have gain_nonneg : 0 ≤ γ * gain m Δ h := by unfold gain; positivity
    have steps (n : ℕ) : P (r + n * (2 * h + 3))
        (max (B * (m + t * m / Δ ^ h)) (B * m + K * γ * (t * m / Δ ^ h) - n * (γ * gain m Δ h))) := by
      induction n with
      | zero => simpa using mono _ _ _ before (le_max_right _ _)
      | succ n ih =>
        rw [Nat.succ_mul n, ← add_assoc]
        refine mono _ _ _ (step h ge lt _ _ ih) (max_le (le_max_left _ _) ?_)
        rw [← max_sub_sub_right]
        exact max_le_max (by linarith) (by push_cast; linarith)
    refine mono _ _ _ (steps _) (max_le le_rfl ?_)
    have enough : K * t * (2 / 3) ^ h * (γ * gain m Δ h) = K * γ * (t * m / Δ ^ h) := by
      simp only [gain, div_pow]
      field_simp
    linarith [mul_le_mul_of_nonneg_right (Nat.le_ceil (K * t * (2 / 3) ^ h)) gain_nonneg,
      (by positivity : 0 ≤ B * (t * m / Δ ^ h))]
  -- All stages before `h`. The sum of `(2 j + 3) (2 / 3) ^ j` over `j ≥ h` is `(6 h + 21) (2 / 3) ^ h`.
  have stages (h) (ge : h₀ ≤ h) (le : h ≤ last) : ∃ r : ℕ,
      r + K * t * (6 * h + 21) * (2 / 3) ^ h ≤ K * t * (6 * h₀ + 21) + (h ^ 2 + 2 * h) ∧
        P r (B * m + K * γ * (t * m / Δ ^ h)) := by
    induction h, ge using Nat.le_induction with
    | base =>
      refine ⟨0, ?_, mono _ _ _ start (le_add_of_nonneg_of_le (by positivity) ?_)⟩
      · rw [Nat.cast_zero, zero_add]
        exact le_add_of_le_of_nonneg
          (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))) (by positivity)
      · rw [hK, add_mul]
        exact le_add_of_le_of_nonneg (le_of_eq (by field_simp)) (by positivity)
    | succ h ge ih =>
      obtain ⟨r, few, before⟩ := ih (by omega)
      refine ⟨_, ?_, mono _ _ _ (stage h ge le r before) ?_⟩
      · have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (a := K * t * (2 / 3) ^ h) (by positivity)).le
          (by positivity : (0 : ℝ) ≤ 2 * h + 3)
        rw [pow_succ _ h]
        push_cast
        linarith
      · rw [hK, add_mul, mul_add]
        exact add_le_add le_rfl (le_add_of_nonneg_of_le (by positivity) (le_of_eq (by rw [pow_succ]; field_simp)))
  obtain ⟨r, few, reached⟩ := stages last lt.le le_rfl
  have one_le : (1 : ℝ) ≤ last := Nat.one_le_cast.2 (by omega)
  refine ⟨r, ?_, mono _ _ _ reached ?_⟩
  · nlinarith [(by positivity : 0 ≤ K * t * (6 * last + 21) * (2 / 3) ^ last),
      (by positivity : 0 ≤ (3 + B + K * γ) * t + (K * (6 * h₀ + 21) + B + K * γ) * last ^ 2)]
  · linarith [(by positivity :
      0 ≤ (K * (6 * h₀ + 21) + 3 + K * γ) * m + (K * (6 * h₀ + 21) + 3 + B) * (t * m / Δ ^ last))]

/-- About `√(log m)` stages leave a fraction `1 / log m` of the entropy missing. -/
theorem exists_last_stage {Δ : ℕ} (hΔ : 2 ≤ Δ) (h₀ : ℕ) :
    ∀ᶠ m in atTop, ∃ last, h₀ < last ∧ last ^ 2 ≤ Nat.log 2 m ∧ Nat.log 2 m ≤ Δ ^ last ∧ Δ ^ last * Δ ^ last ≤ m := by
  have square (n) (large : 6 ≤ n) : (n + 1) ^ 2 ≤ 2 ^ n := by
    induction n, large using Nat.le_induction with
    | base => norm_num
    | succ n large ih => rw [pow_succ 2]; nlinarith
  filter_upwards [eventually_ge_atTop (2 ^ (h₀ + 6 + Δ * Δ) ^ 2), eventually_gt_atTop 0] with m large pos
  have late := Nat.le_sqrt'.2 (Nat.le_log_of_pow_le one_lt_two large)
  have lower := Nat.sqrt_le' (Nat.log 2 m)
  have upper := Nat.lt_succ_sqrt' (Nat.log 2 m)
  generalize (Nat.log 2 m).sqrt = last at *
  refine ⟨last, by omega, lower, upper.le.trans ((square last (by omega)).trans (Nat.pow_le_pow_left hΔ _)), ?_⟩
  calc Δ ^ last * Δ ^ last ≤ (2 ^ last) ^ last :=
        mul_pow Δ Δ last ▸ Nat.pow_le_pow_left (le_trans (by omega) Nat.lt_two_pow_self.le) _
    _ ≤ 2 ^ Nat.log 2 m := by rw [← pow_mul, ← sq]; exact Nat.pow_le_pow_right two_pos lower
    _ ≤ m := Nat.pow_log_le_self 2 pos.ne'

end OptimalRounds.Sparse
