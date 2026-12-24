import GowersFour.Background.PrimeField
import Shared.Probability.Entropy.Sums
/-!
# Entropy and subspaces

The paper measures entropy to base `p`, and the library measures it in bits. So here a dimension is worth `logb 2 p`.
-/

noncomputable section

open Law Module Real

namespace GowersFour

variable {p : ℕ} [Fact p.Prime] {G Ω β : Type} [AddCommGroup G] [Module (ZMod p) G] [Finite G]

theorem logb_prime_pos : 0 < logb 2 p := logb_pos one_lt_two one_lt_prime

theorem logb_prime_rpow (r : ℝ) : logb 2 ((p : ℝ) ^ r) = r * logb 2 p := logb_rpow_eq_mul_logb_of_pos prime_pos

theorem entropy_unif_eq : (unif G).entropy = finrank (ZMod p) G * logb 2 p := by
  have := Fintype.ofFinite G
  rw [entropy_unif, ← Nat.card_eq_fintype_card, card_eq_rpow (p := p), logb_prime_rpow]

theorem entropy_uniformOn (V : Submodule (ZMod p) G) : (uniformOn V).entropy = dim V * logb 2 p :=
  ((unif V).entropy_map_of_injective Subtype.val_injective).trans entropy_unif_eq

variable (p) in
theorem entropy_le_finrank (μ : Law G) : μ.entropy ≤ finrank (ZMod p) G * logb 2 p := by
  have := Fintype.ofFinite G
  rw [← entropy_unif_eq, entropy_unif]
  exact μ.entropy_le_logb_card

/-- In each fibre, a variable that depends on `Z` can be given the value that `Z` has there. -/
theorem condEntropy_eq_ex_given {α : Type} (μ : Law Ω) (X : β → Ω → α) (Z : Ω → β) :
    μ.condEntropy (fun w => X (Z w) w) Z = (μ.map Z).ex fun z => ((μ.cond (Z · = z)).map (X z)).entropy := by
  rw [condEntropy_eq_ex]
  refine ex_congr_support _ fun z hz => congrArg entropy (map_congr_support _ fun w hw => ?_)
  rw [((mem_support_cond (show 0 < μ.pr (Z · = z) from mass_pos hz)).1 hw).2]

/-- If `Y` determines `X` modulo `V`, then `H(X) ≤ H(Y) + dim V`. -/
theorem entropy_le_add_dim (μ : Law Ω) (X : Ω → G) (Y : Ω → β) (V : Submodule (ZMod p) G)
    (h : ∀ w ∈ μ.support, ∀ w' ∈ μ.support, Y w = Y w' → X w - X w' ∈ V) :
    (μ.map X).entropy ≤ (μ.map Y).entropy + dim V * logb 2 p := by
  obtain ⟨proj, mem, fix⟩ := exists_projection V
  let part (w : Ω) : V := ⟨proj (X w), mem _⟩
  refine (μ.entropy_map_mono X (fun w => (Y w, part w)) fun w hw w' hw' e => ?_).trans
    ((μ.entropy_pair_le Y part).trans (add_le_add le_rfl (entropy_le_finrank p _)))
  rw [← sub_eq_zero, ← fix _ (h w hw w' hw' (congrArg (·.1) e)), map_sub, sub_eq_zero]
  exact congrArg (·.2.1) e

/-- A large set carries a distribution of almost full entropy. -/
theorem Large.exists_law {r : ℝ} {E : G → Prop} (h : Large p r ((unif G).pr E)) :
    ∃ ν : Law G, (∀ x ∈ ν.support, E x) ∧ (finrank (ZMod p) G - r) * logb 2 p ≤ ν.entropy := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨x, hx⟩ := exists_of_pr_pos _ h.pos
  have nonempty : Finset.Nonempty {x | E x} := ⟨x, by simpa using hx⟩
  refine ⟨unifOn _ nonempty, by simp, ?_⟩
  rw [Large, pr_unif, ← Nat.card_eq_fintype_card, card_eq_rpow (p := p), le_div_iff₀ (prime_rpow_pos _),
    ← rpow_add prime_pos, neg_add_eq_sub] at h
  rw [entropy_unifOn, ← logb_prime_rpow]
  exact logb_two_le_logb_two (prime_rpow_pos _) h

end GowersFour
