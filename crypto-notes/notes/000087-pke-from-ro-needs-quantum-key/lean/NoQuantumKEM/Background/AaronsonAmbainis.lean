import NoQuantumKEM.Background.Weights
import AaronsonAmbainis.Simulation

/-!
# Two results on random oracles

Section 6.2 of the paper. These are the two theorems that we take from the companion paper (note 000140) on the Aaronson–Ambainis
conjecture. They are proved in that paper's project, for every finite product space.
-/

namespace NoQuantumKEM
open Cryptography (QueryAlg)
open AaronsonAmbainis (law_uniform standardAccess standardAccess_oracle)
open AaronsonAmbainis.ProductSpace (uniform)

variable {X Y : Register} {f : (X → Y) → ℝ} {δ : ℝ} {k : ℕ}

/-- **Proposition 6.2.** Suppose that weights of total `L` bound the squares of the changes of `f`, and that every point
is light on average. Then `f` is concentrated around each of its medians `m`. -/
theorem concentration {W : (X → Y) → X → ℝ} {L m : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hk : 1 ≤ k)
    (nonneg : ∀ G x, 0 ≤ W G x) (total : ∀ G, ∑ x, W G x ≤ L)
    (changes : ∀ G G', (f G' - f G) ^ 2 ≤ changedWeight (W G) G G')
    (light : ∀ x, (unif (X → Y)).ex (W · x) ≤ δ ^ 6 / (2 ^ 13 * k ^ 2 * L ^ 2))
    (below : 1 / 2 ≤ (unif (X → Y)).pr (f · ≤ m)) (above : 1 / 2 ≤ (unif (X → Y)).pr (m ≤ f ·)) :
    (unif (X → Y)).pr (fun U => δ < |f U - m|) ≤ 2 / 2 ^ k := by
  rw [← law_uniform] at light below above ⊢
  exact AaronsonAmbainis.thin_tails_from_squares (uniform X Y) f W L δ m k hL ⟨nonneg, total⟩ changes hδ hk light
    ⟨below, above⟩

theorem exists_median (f : (X → Y) → ℝ) :
    ∃ m, 1 / 2 ≤ (unif (X → Y)).pr (f · ≤ m) ∧ 1 / 2 ≤ (unif (X → Y)).pr (m ≤ f ·) := by
  obtain ⟨G, median⟩ := AaronsonAmbainis.exists_median (Ω := uniform X Y) f
  rw [← law_uniform]
  exact ⟨f G, median.below, median.above⟩

/-- **Theorem 6.3.** A decision tree approximates an acceptance probability, except on exponentially few oracles. -/
theorem IsAcceptance.simulation [AddCommGroup Y] {n : ℕ} (h : IsAcceptance f n) (hn : 1 ≤ n) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 1 ≤ k) :
    ∃ g : QueryAlg X Y ℝ, g.AtMost ⌊2 ^ 26 * n ^ 5 * k ^ 3 / δ ^ 3⌋₊ ∧ (∀ H, g.run H ∈ Set.Icc 0 1) ∧
      (unif (X → Y)).pr (fun U => δ < |f U - g.run U|) ≤ 3 / 2 ^ k := by
  obtain ⟨A, queries, accepts⟩ := h
  obtain ⟨tree, depth, bounded, accurate⟩ :=
    (AaronsonAmbainis.quantum_simulation _ (standardAccess X Y) A n δ hn queries hδ hδ1).2 k hk
  obtain ⟨g, cost, run⟩ := tree.exists_queryAlg depth
  exact ⟨g, cost, fun H => run H ▸ bounded H,
    by simpa only [law_uniform, standardAccess_oracle, run, accepts] using accurate⟩

end NoQuantumKEM
