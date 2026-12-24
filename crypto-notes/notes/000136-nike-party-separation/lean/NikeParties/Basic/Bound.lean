import Shared.LinearAlgebra.Sums
import Shared.Probability.Concentration.Jensen

/-! # The function `φ` of equation (6.1) is convex, with slope at most `k` -/

noncomputable section

namespace NikeParties

/-- What the eavesdropper achieves against `k + d` parties with list size `s` and agreement probability `ρ`. -/
def φ (k d s : ℕ) (ρ : ℝ) : ℝ := (ρ / s) ^ (k / d : ℝ)

variable {k d : ℕ} {β ρ : ℝ}

theorem φ_nonneg (k d s : ℕ) (h : 0 ≤ ρ) : 0 ≤ φ k d s ρ := Real.rpow_nonneg (div_nonneg h s.cast_nonneg) _

theorem φ_mono {s : ℕ} (h0 : 0 ≤ ρ) (h : ρ ≤ β) : φ k d s ρ ≤ φ k d s β :=
  Real.rpow_le_rpow (div_nonneg h0 s.cast_nonneg) (div_le_div_of_nonneg_right h s.cast_nonneg) (by positivity)

/-- On `[0, 1]` the function has tangents that lie below it, with slopes between 0 and `k`. -/
theorem exists_tangent (hd : 1 ≤ d) (hdk : d ≤ k) (s : ℕ) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ k ∧ ∀ ρ, 0 ≤ ρ → φ k d s β + a * (ρ - β) ≤ φ k d s ρ := by
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have p1 : (1 : ℝ) ≤ k / d := (one_le_div (by linarith)).2 (by exact_mod_cast hdk)
  have pk : (k / d : ℝ) ≤ k := div_le_self k.cast_nonneg d1
  obtain zero | pos := (div_nonneg h0 s.cast_nonneg).eq_or_lt
  · refine ⟨0, le_rfl, k.cast_nonneg, fun ρ hρ => le_trans ?_ (φ_nonneg k d s hρ)⟩
    rw [φ, ← zero, Real.zero_rpow (by linarith), zero_mul, add_zero]
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at pos)
  have power : (β / s) ^ (k / d - 1 : ℝ) ≤ 1 := Real.rpow_le_one pos.le ((div_le_self h0 s1).trans h1) (by linarith)
  refine ⟨k / d * (β / s) ^ (k / d - 1 : ℝ) / s, by positivity,
    (div_le_self (by positivity) s1).trans ((mul_le_of_le_one_right (by positivity) power).trans pk), fun ρ hρ => ?_⟩
  exact le_of_eq_of_le (by rw [φ]; ring) (Real.tangent_le_rpow p1 pos (div_nonneg hρ s.cast_nonneg))

/-- Jensen's inequality, for a random variable whose mean may fall short of `β` by `δ`. -/
theorem φ_le_ex {Ω : Type} (hd : 1 ≤ d) (hdk : d ≤ k) (s : ℕ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (μ : Law Ω) {X : Ω → ℝ}
    (nonneg : ∀ ω, 0 ≤ X ω) {δ : ℝ} (hδ : 0 ≤ δ) (mean : β - δ ≤ μ.ex X) :
    φ k d s β - k * δ ≤ μ.ex fun ω => φ k d s (X ω) := by
  obtain ⟨a, a0, ak, tangent⟩ := exists_tangent hd hdk s h0 h1
  refine le_trans ?_ (μ.ex_mono fun ω => tangent _ (nonneg ω))
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_sub, Law.ex_const, Law.ex_const]
  linarith [mul_le_mul_of_nonneg_left mean a0, mul_le_mul_of_nonneg_right ak hδ]

end NikeParties
