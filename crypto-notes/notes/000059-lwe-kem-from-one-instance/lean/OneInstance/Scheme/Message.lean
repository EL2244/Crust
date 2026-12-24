import OneInstance.Scheme.Hybrid
import OneInstance.Scheme.TestCost

/-!
# From an eavesdropper to a test (Section 4.1)

Her chance of finding the message declines to that of a lucky guess as the `ℓ` syndromes are replaced by uniform vectors. So
if her chance is much larger than that, the test for some position has a large gap.
-/

noncomputable section
namespace OneInstance
open Parameters

/-- If the test for every position has a gap of at most `ε`, then the eavesdropper rarely finds the message. -/
theorem finds_le_of_gaps {P : Parameters} (listed : P ∈ sets) {N : ℕ} (E : P.Eavesdropper N) {ε : ℝ} (nonneg : 0 ≤ ε)
    (gaps : ∀ i, P.GapAtMost (P.messageTest i E) ε) : √(P.finds E) ≤ √P.ρ ^ P.ℓ * (√(N / 2 ^ P.m) + P.ℓ * ε) := by
  have hybrid := hybrid_of_gaps listed nonneg (F := fun _ found => found = true) (P.uniformAt_game E)
    (fun i => by simpa only [exists_const, messageTest] using gaps (.inl i))
    fun c j => Subsingleton.elim 0 c ▸ gaps (.inr j)
  rw [← P.real_game E]
  simpa [ℓ] using hybrid

/-- In the smallest set, an eavesdropper with a chance `p ≥ 2⁻²⁴⁰` gives a test with a gap above `√(Λ p / 2³⁵)`. -/
theorem exists_position {p : ℝ} (likely : 1 / 2 ^ 240 ≤ p) {E : set₁.Eavesdropper 1} (finds : p ≤ set₁.finds E) :
    ∃ i, ¬set₁.GapAtMost (set₁.messageTest i E) √(set₁.Λ * p / 2 ^ 35) := by
  by_contra! gaps
  have bound := (Real.sqrt_le_sqrt finds).trans (finds_le_of_gaps (by simp [sets]) E (Real.sqrt_nonneg _) gaps)
  have p_pos : 0 < p := lt_of_lt_of_le (by positivity) likely
  have Λ_pos : 0 < set₁.Λ := Real.rpow_pos_of_pos two_pos _
  have square : (√set₁.ρ ^ set₁.ℓ) ^ 2 = set₁.ρ ^ set₁.ℓ := by
    rw [pow_right_comm, Real.sq_sqrt (zero_le_one.trans set₁.one_le_ρ)]
  -- A lucky guess accounts for at most 1% of `√p`.
  have lucky : √set₁.ρ ^ set₁.ℓ * √((1 : ℕ) / 2 ^ set₁.m) ≤ 0.01 * √p := by
    have ties : set₁.ρ ^ set₁.ℓ ≤ 2 := ρ₁_pow_le.trans (by numerical)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, mul_pow, square, Real.sq_sqrt (by positivity), Real.sq_sqrt p_pos.le, show set₁.m = 256 from rfl,
      Nat.cast_one]
    linarith
  -- The gaps account for at most 96%, because the loss is below 35 bits.
  have steps : √set₁.ρ ^ set₁.ℓ * (set₁.ℓ * √(set₁.Λ * p / 2 ^ 35)) ≤ 0.96 * √p := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, mul_pow, mul_pow, square, Real.sq_sqrt (by positivity), Real.sq_sqrt p_pos.le]
    have total : set₁.ρ ^ set₁.ℓ * set₁.ℓ ^ 2 * set₁.Λ ≤ 0.92 * 2 ^ 35 := loss.1.trans (by numerical)
    linarith [mul_le_mul_of_nonneg_right total p_pos.le]
  linarith [Real.sqrt_pos.2 p_pos]

end OneInstance
