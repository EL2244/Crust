import RandomizedEncodings.Labels.Statements
import RandomizedEncodings.Labels.FromCalls
import RandomizedEncodings.Narrowing.Parameters
import RandomizedEncodings.Narrowing.Steps

/-! # Theorem 7.7

Each group of links in the chain becomes one step. -/

noncomputable section

namespace RandomizedEncodings

open Complexity

/-- **Lemma 7.6.** A chain of links is a step. -/
theorem Chain.hasStep {Y : Type} {ϰ ρ w τ K D : ℕ} {S Z : Set (Y → F2)} (h : Chain ϰ ρ w τ S Z)
    (hK : τ * 2 ^ (w + ϰ) ≤ K) (hD : τ * ϰ + 2 ≤ D) : HasStep (2 ^ (τ * ρ)) K D S Z := fun J ψ hψ => by
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 2 := ⟨D - 2, by omega⟩
  exact EncodedBy.replaceable
    ((h.encodedBy hψ).mono (Nat.mul_le_mul_left _ (by rw [Nat.card_fin]; omega)) (by omega) (by omega))

theorem few_steps : FewSteps := by
  intro δ hδ
  obtain ⟨c, hc, hcδ, C, large⟩ := Narrowing.chain_of_circuit hδ
  refine ⟨c, hc, hcδ, C + 2, large.mono ?_⟩
  rintro u ⟨ϰ, ρ, r, g, hϰ, hr, hg, few, depth, rate, chain⟩ ℓ k f hf
  obtain ⟨S, top, bottom, groups⟩ := (chain ℓ k f hf).groups
  have padding : g * 2 ^ (C * u + ϰ) ≤ 2 ^ ((C + 2) * u) := by
    have := Nat.le_mul_of_pos_right g hϰ
    have := Nat.le_mul_of_pos_left ϰ hg
    refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := g)).le).trans ?_
    rw [← pow_add, add_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
  refine ⟨r, S, fun _ => 2 ^ (g * ρ), hr, few, top, bottom,
    fun i hi => ⟨Nat.one_le_two_pow, (groups i hi).hasStep padding depth⟩, ?_⟩
  rw [Finset.prod_const, Finset.card_range, ← pow_mul]
  exact Nat.pow_le_pow_right two_pos rate

end RandomizedEncodings
