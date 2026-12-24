import Shared.Probability.Entropy.Conditional
import RandomShortening.Basic.Parameters
import RandomShortening.Basic.Subspaces

/-!
# Three scales

The layers of a tower have dimension at least `D ^ 100`. We look at them through linear maps of rank at most `D ^ 5`, whose
values take `D ^ 6` bits. The gap between the two makes a number of error terms smaller than `ξ = D⁻¹⁶`.
-/

noncomputable section

namespace RandomShortening

open Module Submodule

variable {F V Ω α γ : Type}

namespace Params

variable (p : Params F)

/-- The unit of error in a tower. -/
def ξ : ℝ := (p.D : ℝ)⁻¹ ^ 16

theorem ξ_pos : 0 < p.ξ := pow_pos (inv_pos.2 p.D_pos_real) _

/-- One spare factor of `D` absorbs a constant. -/
theorem mul_le_inv_pow {x y : ℝ} {j n : ℕ} (k : ℕ) (hx : x ≤ 10 ^ 10 * (p.D : ℝ) ^ k) (nonneg : 0 ≤ y)
    (hy : y ≤ (p.D : ℝ)⁻¹ ^ n) (spare : k + j < n := by decide) : x * y ≤ (p.D : ℝ)⁻¹ ^ j := by
  have large := p.D_large_real
  have pos := p.D_pos_real
  calc x * y ≤ (p.D : ℝ) ^ (k + 1) * (p.D : ℝ)⁻¹ ^ (k + 1 + j) := by
        refine mul_le_mul (hx.trans ?_) (hy.trans ?_) nonneg (by positivity)
        · rw [pow_succ' (p.D : ℝ)]
          exact mul_le_mul_of_nonneg_right large (by positivity)
        · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by omega)
    _ = _ := by rw [pow_add _ (k + 1), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul]

theorem inv_D_le : (p.D : ℝ)⁻¹ ≤ 1 / 10 ^ 10 := by
  rw [one_div]
  exact inv_anti₀ (by norm_num) p.D_large_real

theorem D_mul_ξ_le : p.D * p.ξ ≤ 1 / 10 ^ 10 := by
  have : p.D * p.ξ ≤ (p.D : ℝ)⁻¹ ^ 1 := p.mul_le_inv_pow (n := 16) 1 (by linarith [p.D_pos_real]) p.ξ_pos.le le_rfl
  exact (pow_one (p.D : ℝ)⁻¹ ▸ this).trans p.inv_D_le

theorem ξ_le : p.ξ ≤ 1 / 10 ^ 10 :=
  (le_mul_of_one_le_left p.ξ_pos.le (by linarith [p.D_large_real])).trans p.D_mul_ξ_le

/-- A message of `D ^ k` bits is nothing, per dimension of a layer. -/
theorem pow_le_mul_ξ {K : ℕ} (large : p.D ^ 100 ≤ K) (k : ℕ) (hk : k + 16 ≤ 100 := by decide) :
    (p.D : ℝ) ^ k ≤ K * p.ξ := by
  rw [ξ, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos p.D_pos_real _), ← pow_add]
  exact_mod_cast (Nat.pow_le_pow_right p.D_pos hk).trans large

end Params

theorem logb_le_of_le_two_pow {n k : ℕ} (h : n ≤ 2 ^ k) : Real.logb 2 n ≤ k := by
  simpa using Real.logb_natCast_le_logb_natCast one_le_two h

variable [Field F] [AddCommGroup V] [Module F V] [Finite V] (p : Params F)

theorem Params.card_space_le : Nat.card V ≤ 2 ^ (p.a * finrank F V) := by
  rw [Module.natCard_eq_pow_finrank (K := F), pow_mul]
  exact Nat.pow_le_pow_left p.card_le _

theorem Params.card_small_le (small : finrank F V ≤ p.D ^ 5) : Nat.card V ≤ 2 ^ p.D ^ 6 := by
  refine p.card_space_le.trans (Nat.pow_le_pow_right two_pos ?_)
  rw [pow_succ' p.D 5]
  exact Nat.mul_le_mul (by have := p.sizes; omega) small

theorem Params.logb_card_small_le [Fintype V] (small : finrank F V ≤ p.D ^ 5) :
    Real.logb 2 (Fintype.card V) ≤ (p.D : ℝ) ^ 6 := by
  exact_mod_cast logb_le_of_le_two_pow (Nat.card_eq_fintype_card (α := V) ▸ p.card_small_le small)

theorem Params.entropy_small_le (small : finrank F V ≤ p.D ^ 5) (μ : Law V) : μ.entropy ≤ (p.D : ℝ) ^ 6 :=
  letI := Fintype.ofFinite V
  μ.entropy_le_logb_card.trans (p.logb_card_small_le small)

/-- A subspace is described by a spanning list. -/
theorem Params.entropy_subspace_le (small : finrank F V ≤ p.D ^ 5) (μ : Law (Submodule F V)) :
    μ.entropy ≤ (p.D : ℝ) ^ 11 := by
  let _ := Fintype.ofFinite (Submodule F V)
  have onto : Function.Surjective fun u : Fin (p.D ^ 5) → V => rowSpan F u := fun S => by
    obtain ⟨b, -, hb⟩ := S.exists_linearIndependent_span_eq rfl
    refine ⟨fun i => if h : i < finrank F S then b ⟨i, h⟩ else 0, le_antisymm (span_le.2 ?_) (hb.ge.trans (span_mono ?_))⟩
    · rintro _ ⟨i, rfl⟩
      dsimp only
      split_ifs
      exacts [hb.le (subset_span ⟨_, rfl⟩), S.zero_mem]
    · rintro _ ⟨i, rfl⟩
      exact ⟨⟨i, i.2.trans_le (S.finrank_le.trans small)⟩, dite_eq_left i.2⟩
  have : Nat.card (Submodule F V) ≤ 2 ^ p.D ^ 11 :=
    calc _ ≤ Nat.card (Fin (p.D ^ 5) → V) := Nat.card_le_card_of_surjective _ onto
      _ = Nat.card V ^ p.D ^ 5 := by rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
      _ ≤ (2 ^ p.D ^ 6) ^ p.D ^ 5 := Nat.pow_le_pow_left (p.card_small_le small) _
      _ = _ := by rw [← pow_mul, ← pow_add]
  exact_mod_cast μ.entropy_le_of_card_le (Nat.card_eq_fintype_card (α := Submodule F V) ▸ this)

end RandomShortening
