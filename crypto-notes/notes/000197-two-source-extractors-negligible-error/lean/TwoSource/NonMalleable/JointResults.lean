import TwoSource.BiasedChoice
import TwoSource.Condenser.Definition

/-!
# The true and the tampered elections choose together

The choice in `uniformGiven_chosen` is now the list of all the results. It fails when the true result does, so only the
true elections have to be fair.
-/

noncomputable section

namespace TwoSource

variable {Ω ι α β γ ζ : Type} [Finite γ] [Nonempty γ] {μ : Law Ω} {m u L : ℕ} {ε : ℝ}

/-- For fair and simple elections, on up to `u` inputs of which number `j₀` is the true one, the bias only doubles the
fraction `ε` of failing results. -/
theorem FairAndSimple.uniformGiven {Cond : α → β → BitString m} {X : ι → Ω → α} {B : Finset β}
    {𝓕 : Finset (Ω → Prop)} (elections : FairAndSimple Cond u L μ X B 𝓕) (hL : 2 * (u * m) ≤ L)
    {J : Type} [Fintype J] (hJ : Fintype.card J ≤ u) (i : J → ι) (y : J → β) (j₀ : J) (hy : y j₀ ∉ B)
    {Fails : BitString m → Prop} (rare : (unif (BitString m)).pr Fails ≤ ε)
    (A : (J → BitString m) → Ω → γ) (Z : (J → BitString m) → Ω → ζ)
    (works : ∀ σ, ¬Fails (σ j₀) → ∀ F ∈ 𝓕, WorksFor μ (A σ) (Z σ) F (2⁻¹ ^ (2 * L))) :
    μ.UniformGiven (fun ω => A (fun j => Cond (X (i j) ω) (y j)) ω) (fun ω => Z (fun j => Cond (X (i j) ω) (y j)) ω)
      (2 * ε + 2 * 2⁻¹ ^ m) := by
  classical
  refine (uniformGiven_chosen (𝓕 := 𝓕) (N := 2 ^ L) (δ := 2⁻¹ ^ (2 * (u * m)))
    (fun ω j => Cond (X (i j) ω) (y j)) A Z (fun σ => Fails (σ j₀)) (by positivity) (by positivity)
    (fun σ => by simpa only [← funext_iff] using elections.simple J i y σ hJ) works).mono ?_
  have failing := rare_stays_rare (elections.fair (i j₀) (y j₀) hy) Fails
  have results : Fintype.card (J → BitString m) ≤ 2 ^ (u * m) := by
    rw [Fintype.card_fun, card_bitString, ← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right m hJ)
  have hm : m ≤ u * m := Nat.le_mul_of_pos_left m ((Fintype.card_pos_iff.2 ⟨j₀⟩).trans_le hJ)
  have each : ((2 ^ L : ℕ) : ℝ) * 2⁻¹ ^ (2 * L) ≤ 2⁻¹ ^ (2 * (u * m)) := mul_half_pow_le le_rfl (by omega)
  have all := mul_half_pow_le (b := 2 * (u * m)) (c := m) results (by omega)
  have := mul_le_mul_of_nonneg_left each (Nat.cast_nonneg (Fintype.card (J → BitString m)))
  rw [mul_add]
  linarith

end TwoSource
