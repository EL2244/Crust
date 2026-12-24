import LatticeGap.Simulation.Equations
/-! # Simulating the public key (Lemma 11.3) -/
noncomputable section
namespace LatticeGap
open Complexity Filter Matrix

/-- **Lemma 11.3.** The simulated key has been blurred `h` or `h + 1` times, as the parity decides. -/
theorem keySimulator_simulates : ∀ᶠ n : ℕ in atTop, ∀ (q : Modulus n) (h : ℕ),
    Simulates (2 ^ (-n / 60 : ℝ)) (keySimulator q · h) fun σ => blurredKey n q.val (h + σ.val) := by
  have small : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-n / 55 : ℝ) ≤ 2 ^ (-n / 60 : ℝ) := by growth
  filter_upwards [hasUniformRatio_coefficientsAndError, small, eventually_ge_atTop 2]
    with n ratio small large q h Q y normal half
  have close := (ratio q Q y normal half h).close
    (real := fun A B₁ B₂ => .pure (A, B₁.1 *ᵥ ofInt y + B₁.2 + A *ᵥ (B₂.1 *ᵥ ofInt y + B₂.2)))
    (ideal := fun A e s => .pure (A, e + A *ᵥ s)) le_rfl
    fun A B₁ B₂ _ related => .of_eq (by rw [eliminate related]) le_rfl
  simp only [keySimulator, equations_eq q Q y h large]
  exact close.mono (le_of_eq_of_le (by ring) small)

end LatticeGap
