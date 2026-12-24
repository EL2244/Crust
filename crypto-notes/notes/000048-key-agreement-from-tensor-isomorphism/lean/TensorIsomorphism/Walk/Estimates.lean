import TensorIsomorphism.Walk.Theorem

/-! # The bounds of Theorem 7.4, from bounds `ℓ` on the length and `d` on the number of children -/

namespace TensorIsomorphism.Ladder

variable {𝓛 : Ladder} {ℓ d : ℕ} {ε ζ δ : ℝ}

theorem nonempty_child (j : 𝓛.Round) : Nonempty (𝓛.Child j) :=
  let ⟨A⟩ := 𝓛.alice.nonempty
  let ⟨B⟩ := 𝓛.bob.nonempty
  ⟨B.choice A.ρ j⟩

theorem Valid.nonneg {size : ℕ} (valid : 𝓛.Valid ζ δ size) : 0 ≤ ζ ∧ 0 ≤ δ :=
  let ⟨u⟩ := nonempty_child (𝓛 := 𝓛) ⟨0, valid.one_le⟩
  let ⟨_, _, close⟩ := valid.preimage_sampling 0 valid.one_le u
  ⟨close.nonneg, (Law.pr_nonneg ..).trans valid.read.2.1⟩

theorem objects_le (hL : 𝓛.L ≤ ℓ) (hD : 𝓛.D ≤ d) (le : ℓ ≤ d) (lam : ℕ) :
    𝓛.N lam * (𝓛.L + 𝓛.D) ≤ 256 * lam * ℓ ^ 2 * d :=
  calc 𝓛.N lam * (𝓛.L + 𝓛.D)
    _ ≤ 8 * lam * (4 * ℓ) ^ 2 * (2 * d) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold Λ; omega) 2)) (by omega)
    _ = 256 * lam * ℓ ^ 2 * d := by ring

theorem advantageBound_le (hL : 𝓛.L ≤ ℓ) (hD : 𝓛.D ≤ d) (le : ℓ ≤ d) (lam : ℕ) (hε : 0 ≤ ε) (hζ : 0 ≤ ζ) (hδ : 0 ≤ δ) :
    𝓛.advantageBound lam ε ζ δ ≤ 16 * lam * ℓ * (d * (3 * ε + 2 * ζ) + δ) := by
  have weight : (𝓛.Λ : ℝ) ≤ 4 * ℓ := by exact_mod_cast (show 𝓛.Λ ≤ 4 * ℓ by unfold Λ; omega)
  have children := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 hD) (show 0 ≤ ε + 2 * ζ by positivity)
  have levels := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 (hL.trans le)) hε
  calc 𝓛.advantageBound lam ε ζ δ
    _ ≤ 4 * lam * 𝓛.Λ * (d * (3 * ε + 2 * ζ) + δ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 4 * lam * (4 * ℓ) * (d * (3 * ε + 2 * ζ) + δ) := by gcongr
    _ = 16 * lam * ℓ * (d * (3 * ε + 2 * ζ) + δ) := by ring

end TensorIsomorphism.Ladder
