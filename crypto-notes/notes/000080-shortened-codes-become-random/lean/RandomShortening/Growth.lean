import Shared.LinearAlgebra.Estimates
import RandomShortening.Round.Round

/-!
# The list is bound to grow (Section 10)

Short lists give the observer a predictor of value `D`. Each round lowers the value by a fraction `1 / ℓ⁴`, so after `ℓ⁵`
rounds it is down to `g / 2`. But a bias of `2⁻ᵍ` keeps it above `g - 3`.
-/

noncomputable section

namespace RandomShortening

open Finset Module

variable {F : Type} [Field F] {p : Params F} {𝔅 : CodeClass F}

/-- At first the observer has only the lists. -/
theorem State.initial (persistent : Persistent p 𝔅) (lists : ShortLists p 𝔅) : State p 𝔅 p.D 1 p.D :=
  ⟨persistent, le_rfl, by exact_mod_cast Nat.le_self_pow (by decide) _, fun K hK =>
    (lists K hK).map (⟨·, ⊥, Law.pure 0⟩) fun ν _ _ list => ⟨list, by simp, ν.ex_le_const (Predictor.surprise_le _ _)⟩⟩

variable [Finite F]

/-- The state after `r` rounds. -/
theorem State.rounds (S : State p 𝔅 p.D 1 p.D) (r : ℕ) (hr : r ≤ p.D) :
    State p 𝔅 (p.D + r * p.D ^ 13) (p.D ^ ((135 * p.m + 230) * r)) (max (p.g / 2) (p.D * (1 - 1 / p.ℓ ^ 4) ^ r)) := by
  induction r with
  | zero => simpa using S.mono (le_max_right _ _)
  | succ r ih =>
    obtain ⟨large, -, -, g_le, N_le⟩ := p.sizes_real
    have g_nonneg := p.g.cast_nonneg (α := ℝ)
    have ratio_le : (1 - 1 / p.ℓ ^ 4 : ℝ) ≤ 1 := sub_le_self _ (by positivity)
    have ratio_nonneg : 0 ≤ (1 - 1 / p.ℓ ^ 4 : ℝ) :=
      sub_nonneg.2 (div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity))
    have below := mul_le_of_le_one_right p.D_pos_real.le (pow_le_one₀ (n := r) ratio_nonneg ratio_le)
    have next := (ih (Nat.le_of_lt hr)).round ⟨le_max_left _ _, max_le (by linarith) below⟩ <| by
      have : (r + 1 : ℝ) * p.D ^ 13 ≤ p.D * p.D ^ 13 := by gcongr; exact_mod_cast hr
      have h₁ := p.absorb 1 15 1
      have h₂ := p.absorb 14 15 1
      push_cast at h₁ h₂
      linarith
    rw [Nat.cast_succ, add_one_mul, ← add_assoc, Nat.mul_succ, pow_add]
    refine next.mono ?_
    rw [Params.gain, div_eq_mul_one_div (max _ _), ← mul_one_sub, max_mul_of_nonneg _ _ ratio_nonneg,
      pow_succ _ r, mul_assoc]
    exact max_le_max (mul_le_of_le_one_right (by positivity) ratio_le) le_rfl

/-- **The list is bound to grow.** No code of dimension `2 ^ κ` has a persistent property that keeps the list short. -/
theorem list_grows (persistent : Persistent p 𝔅) (lists : ShortLists p 𝔅) : 𝔅 (2 ^ p.κ) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ν hν => ?_
  have sizes := p.sizes
  obtain ⟨large, ℓ_le, le_g, -⟩ := p.sizes_real
  have pos : (0 : ℝ) < p.ℓ := by linarith
  have final := (State.initial persistent lists).rounds (p.ℓ ^ 5)
    (((Nat.pow_le_pow_right (by omega) (by decide)).trans p.pow_le_κ).trans (by omega))
  obtain ⟨_, -, serve⟩ := final.advice _ le_rfl
  obtain ⟨Y, -, fits⟩ := serve ν hν
  have value : (p.D * (1 - 1 / p.ℓ ^ 4) ^ p.ℓ ^ 5 : ℝ) ≤ 1 :=
    have le_one : (1 / p.ℓ ^ 4 : ℝ) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
    calc _ ≤ Real.exp 1 ^ p.ℓ * Real.exp (-((p.ℓ ^ 5 : ℕ) * (1 / p.ℓ ^ 4))) := by
          rw [p.D_eq, Nat.cast_pow 2, Nat.cast_ofNat]
          exact mul_le_mul (pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le _) (Real.one_sub_pow_le_exp_neg_mul le_one _)
            (pow_nonneg (sub_nonneg.2 le_one) _) (by positivity)
      _ = 1 := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
          push_cast
          field_simp
          ring
  have excess : p.D ^ ((135 * p.m + 230) * p.ℓ ^ 5) * 2 ≤ 2 ^ p.κ := by
    rw [p.D_eq, ← pow_mul, ← pow_succ]
    refine Nat.pow_le_pow_right two_pos (Nat.lt_of_lt_of_le ?_ p.pow_le_κ)
    have : 135 * p.m + 230 < p.ℓ * p.ℓ := (Nat.mul_le_mul_right p.ℓ p.ℓ_large).trans_lt' (by unfold Params.m; omega)
    linarith [Nat.mul_lt_mul_of_pos_right this (Nat.pow_pos (by omega) : 0 < p.ℓ ^ 6)]
  have : p.D ≤ 2 ^ p.κ := p.D_eq ▸ Nat.pow_le_pow_right two_pos p.ℓ_le_κ
  have := fits.predicts.le_value ((persistent.smallBias ν hν).flat p.β_pos.le) (by rw [finrank_fin_fun]; omega)
  rcases le_max_iff.1 this with h | h <;> linarith [p.a.cast_nonneg (α := ℝ)]

end RandomShortening
