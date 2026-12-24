import CliqueToHypergraph.Sanity.Cliques
import CliqueToHypergraph.Sanity.Graphs
import CliqueToHypergraph.Sanity.Hypergraphs
import PlantedClique.Companion.Hypergraphs
import Shared.Probability.Coupling

/-!
# Tests of the definition of finding a clique

The random graph is Mathlib's G(N, 1/2) with a clique added. Cliques of constant size cannot be found at any cost, so
there the assumption holds outright. Cliques of size C√N can be found, for a large constant C, so the assumption would
be false with O(√N) in place of o(√N). From a logarithmic size on, exhaustive search finds the clique, so there the
assumption is about computation. A planted clique is the planted subhypergraph of order two and bias 1, and planted
subhypergraphs of any order are found above their own threshold.
-/

noncomputable section

namespace PlantedClique.Examples

open Complexity Filter Finset

variable {N k S : ℕ}

open Classical SimpleGraph in
/-- `withClique N K` is the law of the edges of G(N, 1/2), after every two vertices of `K` have been joined. The proof
is in the companion's Lean. -/
theorem graph_is_binomial (K : Finset (Fin N)) (E : Graph N → Prop) : (withClique N K).pr E =
    G(Fin N, ⟨1 / 2, by norm_num⟩).real {G | E fun e => (G ⊔ fromRel fun u v => u ∈ K ∧ v ∈ K).IsClique e.1} := by
  rw [← same_graphs, CliqueToHypergraph.pr_withClique]
  unfold CliqueToHypergraph.Graph.of
  congr!

/-- Planting a clique multiplies the probability of an event by at most 2 for each of its edges. -/
theorem pr_withClique_le (K : Finset (Fin N)) (E : Graph N → Prop) :
    (withClique N K).pr E ≤ 2 ^ K.card.choose 2 * (unif (Graph N)).pr E := by
  have edges : #{e : Subsets N 2 | e.1 ⊆ K} ≤ K.card.choose 2 := by
    rw [← card_powersetCard]
    exact card_le_card_of_injOn Subtype.val (fun e => by simp) Subtype.val_injective.injOn
  refine Law.pr_le_mul_pr_of_mass_le (fun G => ?_) E
  calc (withClique N K).mass G ≤ ∏ e : Subsets N 2, (if e.1 ⊆ K then 2 else 1) * (unif Bool).mass (G e) := by
        rw [withClique, Law.mass_pi, coin_half]
        gcongr with e
        split_ifs
        · exact (Law.pr_le_one _ _).trans (by simp [mass_unif])
        · rw [one_mul]
    _ = 2 ^ #{e : Subsets N 2 | e.1 ⊆ K} * (unif (Graph N)).mass G := by
        rw [prod_mul_distrib, ← prod_filter, prod_const, unif_fun, Law.mass_pi]
    _ ≤ _ := by gcongr; norm_num

/-- So no circuit of any size succeeds more often than the inverse of the expected number of `k`-cliques in a random
graph. -/
theorem success_le {p : ℝ} (h : Findable (withClique N) k S p) : p ≤ 2 ^ k.choose 2 / N.choose k := by
  obtain ⟨A, -, often⟩ := h
  grw [often, expect_subsets]
  gcongr
  -- On each graph the circuit names at most one set.
  let names (K : Subsets N k) (G : Graph N) : Prop := ∀ v, A G v ↔ v ∈ K.1
  have unique (G) : #{K | names K G} ≤ 1 := card_le_one.2 fun K hK L hL =>
    Subtype.ext (Finset.ext fun v => ((mem_filter.1 hK).2 v).symm.trans ((mem_filter.1 hL).2 v))
  calc ∑ K : Subsets N k, (withClique N K).pr (names K) ≤ ∑ K, 2 ^ k.choose 2 * (unif (Graph N)).pr (names K) :=
        sum_le_sum fun K _ => by simpa using pr_withClique_le K.1 (names K)
    _ = 2 ^ k.choose 2 * (unif (Graph N)).ex fun G => #{K | names K G} := by rw [Law.ex_card_filter, mul_sum]
    _ ≤ 2 ^ k.choose 2 := by grw [unique]; simp

/-- The assumption is true for every constant clique size, even for circuits of unbounded size. -/
theorem constant_cliques_are_hidden (hk : 1 ≤ k) : ∀ᶠ N in atTop, ∀ S, ¬Findable (withClique N) k S 0.9 := by
  -- The expected number of such cliques in a random graph grows without bound.
  have many : Tendsto (fun N : ℕ => (N.choose k : ℝ)) atTop atTop :=
    (isEquivalent_choose k).symm.tendsto_atTop (.atTop_div_const (by positivity) (by growth))
  filter_upwards [(many.const_div_atTop (2 ^ k.choose 2)).eventually_lt_const (u := 0.9) (by norm_num)]
    with N seldom S found using (success_le found).not_gt seldom

/-- Above the threshold, a circuit of polynomial size does find the clique. The proof is in the companion's Lean. -/
theorem large_cliques_are_found :
    ∃ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ κ : ℕ, C * √N ≤ κ → κ ≤ N → Findable (withClique N) κ (N ^ C) 0.9 := by
  refine CliqueToHypergraph.large_cliques_findable.imp fun C found => found.mono fun N found κ large fits => ?_
  rw [← findable_iff fits, ← same_graphs]
  exact found κ large fits

/-- From the size 32 ln N on, the graph determines the clique, so a large enough circuit finds it. The proof is in the
companion's Lean. -/
theorem cliques_are_found_by_search :
    ∀ᶠ N : ℕ in atTop, ∀ κ : ℕ, 32 * Real.log N ≤ κ → κ ≤ N → ∃ S, Findable (withClique N) κ S 0.9 :=
  CliqueToHypergraph.cliques_findable_by_search.mono fun N found κ large fits => by
    simpa only [← findable_iff fits, ← same_graphs] using found κ large fits

/-- With the full bias and sets of two vertices, a planted subhypergraph is a planted clique. -/
theorem full_bias_is_clique (n : ℕ) : withDenseSubhypergraph 2 n 1 = withClique n := funext fun K => by
  simp [withDenseSubhypergraph, withClique]

/-- Counting degrees finds a planted set that is large enough for its bias. The proof is in the companion's Lean. -/
theorem large_subhypergraphs_are_found {P : ℕ} (order : 2 ≤ P) : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ 1 → ∀ s ≤ n,
    C * √(n ^ (P - 1) * Real.log n) ≤ |θ| * s ^ (P - 1) → Findable (withDenseSubhypergraph P n θ) s (n ^ C) 0.95 := by
  refine (CliqueToHypergraph.large_subhypergraphs_findable P order).imp fun C found =>
    found.mono fun n found θ small s fits large => ?_
  rw [← findable_iff fits, ← same_hypergraphs]
  exact found θ small s fits large

end PlantedClique.Examples
