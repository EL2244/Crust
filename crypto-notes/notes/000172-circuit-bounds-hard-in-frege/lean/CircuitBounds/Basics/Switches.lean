import CircuitBounds.Basics.Trees
import Shared.Probability.Definitions
/-!
# What a layer of masking achieves
-/
namespace CircuitBounds
variable {V V' : Type}

/-- The conclusion of the switching lemma for circuits (Lemma 10.2). The random projection always reduces `Ψ'` to `Ψ`. The
terms of any `k`-DNF fall into `2k + 1` groups, each of which is settled by `3h` questions, except with probability `2⁻ʰ`. -/
structure Switches (μ : Law (Projection V' V)) (Ψ' : Constraints V') (Ψ : Constraints V) (k h : ℕ) : Prop where
  reduces : ∀ ρ ∈ μ.support, Projection.Reduces ρ Ψ' Ψ
  simplifies : ∀ F : DNF V', (∀ θ ∈ F, θ.length ≤ k) → ∃ group : Term V' → Fin (2 * k + 1), ∀ i,
    (μ.pr fun ρ => ¬(DNF.project ρ {θ | θ ∈ F ∧ group θ = i}).IsSimple Ψ (3 * h)) ≤ 1 / 2 ^ h

end CircuitBounds
