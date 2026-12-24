import CliqueToHypergraph.Clique.Adjacency
import Shared.LinearAlgebra.Estimates

/-!
# The planted clique is the only clique of its size

So a circuit can recognize it among any number of candidates.
-/

noncomputable section

namespace CliqueToHypergraph

open Finset
open scoped symmDiff

variable {N : ℕ}

theorem isNClique_planted {X : Finset (Fin N)} {G : Graph N} (h : G ∈ (withClique X).support) :
    (toSimpleGraph G).IsNClique X.card X := by
  obtain ⟨G, -, rfl⟩ := Law.mem_support_map.1 h
  refine ⟨isClique_iff_adjacent.2 fun u hu v hv => ?_, rfl⟩
  simp [adjacent, insert_subset_iff, hu, hv]

/-- For `S` to be a clique, its vertices `A` outside `X` have to be adjacent to all its other vertices by chance. -/
theorem pr_isClique_le {X S A : Finset (Fin N)} (outside : A ⊆ S \ X) :
    ((withClique X).pr fun G => (toSimpleGraph G).IsClique S) ≤ (1 / 2) ^ (A.card * (S \ A).card) := by
  have law := withClique_map_adjacent X (fun e : A × (S \ A : Finset _) => e.1.1) (·.2.1)
    (fun i j e => (mem_sdiff.1 j.2.2).2 (e ▸ i.1.2)) fun _ _ e e' => Prod.ext (Subtype.ext e) (Subtype.ext e')
  simp only [fun u : A => (mem_sdiff.1 (outside u.2)).2, false_and, ite_false, signs_zero] at law
  refine le_trans ?_ ((congrArg (Law.pr · fun y => ∀ e, y e = true) law).trans ?_).le
  · exact Law.pr_mono (withClique X) fun G clique e =>
      isClique_iff_adjacent.1 clique _ (mem_sdiff.1 (outside e.1.2)).1 _ (mem_sdiff.1 e.2.2).1
  · rw [pr_unif_forall (· = true), pr_unif_eq, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    norm_num

/-- The more vertices `D` we move into or out of `X`, the less likely the result is to be a clique of the same size. -/
theorem pr_toggled_isClique_le (X D : Finset (Fin N)) :
    ((withClique X).pr fun G => (toSimpleGraph G).IsNClique X.card (D ∆ X)) ≤ ((1 / 2) ^ (X.card / 8)) ^ D.card := by
  rw [Finset.symmDiff_def]
  by_cases same : (D \ X ∪ X \ D).card = X.card
  swap
  · rw [Law.pr_eq_zero _ fun _ h => same h.card_eq]; positivity
  obtain ⟨A, sub, half⟩ := exists_subset_card_eq (s := D \ X) (n := ((D \ X).card + 1) / 2) (by omega)
  have h₁ := card_union_of_disjoint (s := D \ X) disjoint_sdiff_sdiff
  have h₂ := card_sdiff_add_card_inter D X
  have h₃ := card_sdiff_add_card_inter X D
  have h₄ := card_sdiff_add_card_eq_card (sub.trans (subset_union_left (s₂ := X \ D)))
  rw [inter_comm] at h₃
  refine (Law.pr_mono _ fun _ h => h.isClique).trans ((pr_isClique_le (sub.trans (by grind))).trans ?_)
  rw [← pow_mul]
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  calc X.card / 8 * D.card ≤ X.card / 8 * (4 * A.card) := Nat.mul_le_mul_left _ (by omega)
    _ = A.card * (4 * (X.card / 8)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- A planted clique of more than about `8 lg N` vertices is nearly always the only clique of its size. -/
theorem pr_other_clique_le (X : Finset (Fin N)) (large : 1000 * N ≤ 2 ^ (X.card / 8)) :
    ((withClique X).pr fun G => ∃ S ≠ X, (toSimpleGraph G).IsNClique X.card S) ≤ 0.002 := by
  refine (Law.pr_mono _ ?_).trans <| (Law.pr_exists_mem_le _ (univ.erase ∅) _).trans <|
    (sum_le_sum fun D _ => pr_toggled_isClique_le X D).trans ?_
  · rintro G ⟨S, ne, clique⟩
    exact ⟨S ∆ X, by simpa using ne, by rwa [symmDiff_symmDiff_cancel_right]⟩
  have small : N * (1 / 2 : ℝ) ^ (X.card / 8) ≤ 0.001 := by
    have large : (1000 * N : ℝ) ≤ 2 ^ (X.card / 8) := by exact_mod_cast large
    rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (pow_pos two_pos _)]
    linarith
  have nonneg : 0 ≤ (1 / 2 : ℝ) ^ (X.card / 8) := pow_nonneg (by norm_num) _
  generalize (1 / 2 : ℝ) ^ (X.card / 8) = x at *
  have binomial := Fintype.sum_pow_mul_eq_add_pow (Fin N) x 1
  simp only [one_pow, mul_one, Fintype.card_fin] at binomial
  rw [sum_erase_eq_sub (mem_univ _), binomial, card_empty, add_comm]
  linarith [Real.one_add_pow_le_exp_mul (x := x) (by linarith) N, Real.exp_le_exp.2 small,
    Real.exp_le_one_add_add_sq (x := 0.001) (by norm_num)]

end CliqueToHypergraph
