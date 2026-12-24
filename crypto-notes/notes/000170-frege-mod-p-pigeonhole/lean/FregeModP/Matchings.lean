import FregeModP.Matchings.Chains
/-!
# The good matchings span (Section 8)

The second half of the argument needs equations for which some rank ρ(k, k+D) is close to the largest dimension. For
the equations of a bijection, the good matchings control both numbers:

1. their monomials span every Q_k, which bounds the dimension from above (this file);
2. those of one size with a large gap are independent, which bounds the rank from below (`Functionals.lean`);
3. many of them have a large gap (`Counting.lean`).

A lexicographic order takes the place of the paper's weight (`Matchings/Order.lean`). In this order the terms of lower
degree that occur are lighter as well, so one induction is enough.
-/
noncomputable section
namespace FregeModP
open Finset Submodule
variable {p m n : ℕ} {μ : Finset (Cell m n)} {M : Submodule (ZMod p) (Matching m n → ZMod p)}

open Rewriting in
/-- Suppose that the unmatched columns `U` before a cell are fewer than its height. No matching sends the rows of a
longest chain to that cell into `U`. Expanding this fact gives a relation in which `μ` is the heaviest term. -/
theorem rewrite_chain {row col : Cell m n → ℕ} (axes : Axes row col) (hμ : IsMatching μ) {last : Cell m n}
    (mem : last ∈ μ) {U : Finset ℕ} (hU : ∀ x, col x < col last → (∀ y ∈ μ, col y ≠ col x) → col x ∈ U)
    (few : #U < height μ last) (tests : (board p m n).I #μ ≤ M)
    (others : ∀ σ, IsMatching σ → Lighter σ μ → #σ ≤ #μ → monomial p σ ∈ M) : monomial p μ ∈ M := by
  obtain ⟨K, sub, chain, length, -, before⟩ := exists_chain_ending_at mem
  obtain ⟨v, hv⟩ := axes.exists_vertex
  have ends (e) (he : e ∈ K) : col e ≤ col last := by
    rcases before e he with rfl | ⟨_, _⟩ <;> cases axes <;> beta_reduce <;> omega
  have disjoint (e) (he : e ∈ K) : e ∉ alternatives row col K last := fun h => (mem_alternatives.1 h).1 he
  have relation := relation (p := p) sub disjoint (fun e => (hv e e).2 rfl) (blocked axes hμ sub hv hU (length ▸ few))
  refine solve sub disjoint (tests relation) fun σ contains within misses size => ?_
  by_cases hσ : IsMatching σ
  · exact others σ hσ (lighter axes sub chain ends hσ contains within misses) size
  · exact monomial_of_not_matching (p := p) hσ ▸ M.zero_mem

/-- Modulo the tests, the monomial of a matching that is not good is a combination of lighter ones. -/
theorem rewrite_of_not_good (hμ : IsMatching μ) (bad : ¬Good μ) (tests : (board p m n).I #μ ≤ M)
    (others : ∀ σ, IsMatching σ → Lighter σ μ → #σ ≤ #μ → monomial p σ ∈ M) : monomial p μ ∈ M := by
  by_contra notMem
  refine bad ⟨hμ, fun e he => not_lt.1 fun few => notMem ?_, fun e he => not_lt.1 fun few => notMem ?_⟩
  · refine rewrite_chain .transposed hμ he (fun x lt free => ?_) ((card_image_le (f := Fin.val)).trans_lt few)
      tests others
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_freeRows.2 fun y hy => Fin.ne_of_val_ne (free y hy), lt⟩)
  · refine rewrite_chain .straight hμ he (fun x lt free => ?_) ((card_image_le (f := Fin.val)).trans_lt few)
      tests others
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_freeColumns.2 fun y hy => Fin.ne_of_val_ne (free y hy), lt⟩)

/-- **Lemma 8.3.** The monomials of the good matchings of size at most `k` span Q_k. -/
theorem good_matchings_span (p m n k : ℕ) :
    (board p m n).B k ≤ (board p m n).I k ⊔ span (ZMod p) (monomial p '' {μ | Good μ ∧ #μ ≤ k}) := by
  refine span_le.2 ?_
  rintro _ ⟨μ, size, rfl⟩
  induction μ using Lighter.wellFounded.induction with | _ μ ih
  by_cases good : Good μ
  · exact mem_sup_right (subset_span ⟨μ, ⟨good, size⟩, rfl⟩)
  by_cases hμ : IsMatching μ
  · exact rewrite_of_not_good hμ good (le_sup_of_le_left (Equations.Filtered.I_mono size))
      fun σ _ lighter le => ih σ lighter (le.trans size)
  · exact monomial_of_not_matching (p := p) hμ ▸ Submodule.zero_mem _

/-- **The dimension of every Q_k is at most the number of good matchings.** -/
theorem dim_le_card_good (p : ℕ) [Fact p.Prime] (m n k : ℕ) : (board p m n).dim k ≤ #(goodMatchings m n 0) := by
  classical
  let images := (goodMatchings m n 0).image fun μ => ((board p m n).I k).mkQ (monomial p μ)
  have spans : ((board p m n).B k).map ((board p m n).I k).mkQ ≤ span (ZMod p) images := by
    refine (map_mono (good_matchings_span p m n k)).trans ?_
    rw [Submodule.map_sup, mkQ_map_self, bot_sup_eq, map_span]
    refine span_mono ?_
    rintro _ ⟨_, ⟨μ, ⟨good, -⟩, rfl⟩, rfl⟩
    exact mem_image_of_mem _ (mem_goodMatchings.2 ⟨good, Nat.zero_le _⟩)
  exact (finrank_mono spans).trans ((finrank_span_finset_le_card images).trans card_image_le)

end FregeModP
