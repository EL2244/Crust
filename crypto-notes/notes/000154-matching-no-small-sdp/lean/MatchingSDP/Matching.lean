import MatchingSDP.Formulations.Factorization
import MatchingSDP.Graphs
import MatchingSDP.Matching.Rank
import Shared.LinearAlgebra.GrowthTactic

/-!
# Perfect matching has no small semidefinite program (Theorems 5.3 and 1.1)

Theorem 5.4 (`gadgetGraph_bound`) gives psd rank about `4^v` on an expander with `v` nodes. Each node takes a constant
number of vertices, so this is `2^Ω(n)`. By duality (Lemma 5.2), a bound on the psd rank of the slack matrix is a bound
on the size of formulations.
-/

namespace MatchingSDP

open Finset Filter

/-- **Theorem 5.3(a).** With gadgets of a large enough constant size, the slack matrix of `Γₙ` has psd rank `2^Ω(n)`. -/
theorem slackMatrix_bound : ∃ L, ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Even n → ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
    PsdRankAtLeast (slackMatrix (hardGraph (8 + 2 * L) n) ε) ((1 - ε) * 2 ^ (c * n)) := by
  obtain ⟨L, admissible⟩ := exists_admissible
  obtain ⟨C, hC⟩ : ∃ C, verticesPerNode (8 + 2 * L) = C := ⟨_, rfl⟩
  have pos : 0 < C := hC ▸ verticesPerNode_pos _
  obtain ⟨v₀, outgrows⟩ : ∃ v₀ : ℕ, ∀ v ≥ v₀, (2 : ℝ) ^ v * (v * (8 + 2 * L)) ≤ 4 ^ v := by growth
  refine ⟨L, (4 * C)⁻¹, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (8 * C), eventually_ge_atTop (v₀ * (4 * C))] with n large larger even ε ε₀ ε₁
  obtain ⟨two, many⟩ := modulus_large (8 + 2 * L) (hC ▸ large)
  have : NeZero (modulus (8 + 2 * L) n) := ⟨by omega⟩
  refine hardGraph_psdRankAtLeast _ even ((gadgetGraph_bound _ _ _ _ _ _ (admissible _ two) ε ε₀ ε₁).mono ?_)
  -- The expander has `v ≥ n / 4C` nodes, and the bound of Theorem 5.4 exceeds `(1 - ε) 2^v`.
  rw [hC, ← card_node] at many
  generalize Fintype.card (Node (modulus (8 + 2 * L) n)) = v at many
  have v_pos : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; omega)
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  calc (2 : ℝ) ^ ((4 * C : ℝ)⁻¹ * n) ≤ 2 ^ (v : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two ((inv_mul_le_iff₀' (by positivity)).2 (by exact_mod_cast many))
    _ ≤ _ := (le_div_iff₀ (by positivity)).2 <| by
        simpa using outgrows v (Nat.le_of_mul_le_mul_right (larger.trans many) (by omega))

variable {V : Type} [Fintype V] {Γ Γ' : SimpleGraph V} {ε s : ℝ}

/-- **From (a) to (b) in Theorem 5.3.** Lemma 5.2, for the weakened odd-set inequalities and the perfect matchings. -/
theorem PsdRankAtLeast.needsSize_of_oddSet (h : PsdRankAtLeast (slackMatrix Γ ε) s) (K : Set (Sym2 V → ℝ))
    (contains : ∀ M, Γ.IsPerfectMatching M → incidence M ∈ K)
    (satisfies : ∀ x ∈ K, ∀ U : Finset V, Odd #U → 1 - ε ≤ ∑ e ∈ cut U, x e) : NeedsSize K (s - 1) :=
  h.needsSize (fun U => (total (cut U.1)).toAffineMap - .const ℝ _ (1 - ε)) (fun M => incidence M.1)
    (fun U x hx => by simpa using satisfies x hx U.1 U.2) (fun M => contains M.1 M.2)
    fun U M => by simp [slackMatrix_apply, sub_add]

/-- **Theorem 5.3**, with degree three. -/
theorem oddSet_bound : OddSetBound := by
  obtain ⟨L, c, c_pos, bound⟩ := slackMatrix_bound
  refine ⟨hardGraph (8 + 2 * L), hardGraph_computableInLogSpace _, hardGraph_degree_le _, c, c_pos, ?_⟩
  filter_upwards [bound] with n rank even ε ε₀ ε₁
  exact ⟨rank even ε ε₀ ε₁, (rank even ε ε₀ ε₁).needsSize_of_oddSet⟩

/-- The perfect matching polytope of any graph that contains `Γ` is such a set, with `ε = 0`. -/
theorem PsdRankAtLeast.needsSize_perfectMatchingPolytope (h : PsdRankAtLeast (slackMatrix Γ 0) s) (le : Γ ≤ Γ') :
    NeedsSize (perfectMatchingPolytope Γ') (s - 1) :=
  h.needsSize_of_oddSet _ (fun _ hM => incidence_mem_polytope (isPerfectMatching_mono hM le)) fun x hx U odd =>
    total_apply _ x ▸ polytope_subset (convex_halfSpace_ge (total (cut U)).isLinear (1 - 0))
      (fun _ hM => by simpa using one_le_sum_cut hM odd) hx

/-- **Corollary 6.1(a).** Every graph between `Γₙ` and `Kₙ` has a perfect matching polytope that needs size `2^Ω(n)`. -/
theorem supergraph_bound : ∃ L, ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Even n →
    ∀ Γ, hardGraph (8 + 2 * L) n ≤ Γ → NeedsSize (perfectMatchingPolytope Γ) (2 ^ (c * n)) := by
  obtain ⟨L, c, c_pos, bound⟩ := slackMatrix_bound
  have absorb : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (c / 2 * n) + 1 ≤ 2 ^ (c * n) := by growth
  refine ⟨L, c / 2, by positivity, ?_⟩
  filter_upwards [bound, absorb] with n rank absorb even Γ le
  exact ((rank even 0 le_rfl one_pos).needsSize_perfectMatchingPolytope le).mono (by linarith)

/-- **Theorem 1.1**, for the complete graph. -/
theorem perfectMatching_bound : PerfectMatchingBound :=
  have ⟨_, c, c_pos, bound⟩ := supergraph_bound
  ⟨c, c_pos, bound.mono fun _ h even => h even _ le_top⟩

/-- **Theorem 1.1**, for graphs of degree three. -/
theorem degreeThree_bound : DegreeThreeBound :=
  have ⟨L, c, c_pos, bound⟩ := supergraph_bound
  ⟨hardGraph (8 + 2 * L), hardGraph_computableInLogSpace _, hardGraph_degree_le _, c, c_pos,
    bound.mono fun _ h even => h even _ le_rfl⟩

end MatchingSDP
