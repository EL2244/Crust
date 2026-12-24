import PlantedClique.Statements
import CliqueToHypergraph.Theorems.Hypergraphs

/-!
# From planted clique to planted hypergraphs (Theorem 10.2)

The reduction is Theorem 1.5 of the companion note, and is proved in the project `planted-clique-to-tensor-pca`. Here we only
check that the two papers speak of the same problems.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Filter Finset
open scoped BigOperators

variable {n k : ℕ}

/-- A larger circuit finds whatever a smaller one does. -/
theorem Findable.mono {V : Type} [Bits V] {hide : Finset (Fin n) → Law V} {S S' : ℕ} {p : ℝ} (h : Findable hide k S p)
    (larger : S ≤ S') : Findable hide k S' p :=
  h.imp fun _ ⟨small, often⟩ => ⟨small.mono larger, often⟩

/-- A set of size at most `√n` fits among `n` vertices. -/
theorem le_of_le_sqrt (small : k ≤ √n) : k ≤ n :=
  Nat.cast_le.1 (small.trans (Real.sqrt_le_self_iff.2 (mod_cast n.eq_zero_or_pos)))

/-- The mean over the sets of `k` vertices, written out. -/
theorem expect_subsets (φ : Subsets n k → ℝ) : 𝔼 K, φ K = (∑ K, φ K) / n.choose k := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin]

/-- The two papers mean the same by finding a hidden set. -/
theorem findable_iff {V : Type} [Bits V] {hide : Finset (Fin n) → Law V} {S : ℕ} {p : ℝ} (fits : k ≤ n) :
    CliqueToHypergraph.Findable n k hide S p ↔ Findable hide k S p := by
  have mean (φ) : (uniformSubset n k).ex φ = 𝔼 K : Subsets n k, φ K := by
    rw [uniformSubset_eq fits, ex_unifOn, card_powersetCard, card_fin, expect_subsets, ← sum_subtype]
    simp
  simp only [CliqueToHypergraph.Findable, Findable, mean]

/-- They plant dense subhypergraphs in the same way. -/
theorem same_hypergraphs (P : ℕ) (θ : ℝ) :
    CliqueToHypergraph.withDenseSubhypergraph P θ = withDenseSubhypergraph P n θ :=
  funext fun _ => congrArg Law.pi (funext fun e => by split_ifs <;> simp [randomSign])

/-- They plant cliques in the same way. -/
theorem same_graphs : CliqueToHypergraph.withClique = withClique n := funext fun K => by
  rw [withClique_eq, planted_eq]
  exact congrArg Law.pi (funext fun e => by by_cases inside : e.1 ⊆ K <;> simp [randomSign, inside])

/-- A planted hypergraph, in the companion's notation for independent signs. -/
theorem withDenseSubhypergraph_eq_signs (P : ℕ) (θ : ℝ) (S : Finset (Fin n)) :
    withDenseSubhypergraph P n θ S = signs fun e => if e.1 ⊆ S then θ else 0 :=
  (congrFun (same_hypergraphs P θ) S).symm

/-- Our assumption gives the companion's, which differs from it only in notation. -/
theorem same_assumption (assumption : PlantedCliqueAssumption) : CliqueToHypergraph.PlantedCliqueAssumption :=
  fun κ positive small C => by
    filter_upwards [assumption κ positive small C, small.def one_pos] with N hard small
    rwa [findable_iff (le_of_le_sqrt (by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using small)), same_graphs]

/-- **Theorem 10.2.** -/
theorem subhypergraphs_are_hard : SubhypergraphsAreHard := fun assumption P order δ faint C => by
  have fits : ∀ᶠ n : ℕ in atTop, √n / Real.log n ≤ n := by growth
  filter_upwards [clique_to_subhypergraph (same_assumption assumption) P order δ faint C, fits]
    with n hard fits θ small s low high
  rw [← findable_iff (Nat.cast_le.1 (high.trans fits)), ← same_hypergraphs]
  exact hard θ small s low high

end PlantedClique
