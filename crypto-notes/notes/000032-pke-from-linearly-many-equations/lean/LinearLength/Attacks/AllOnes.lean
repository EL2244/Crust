import LinearLength.Attacks.OnTheLists
import LinearLength.Blocks
import LinearLength.RankTest
import LinearLength.RankTest.Algorithm

/-!
# With all coefficients equal to `1`, the problem is easy (Section 5)

This is the weakness that the secret key exploits, and that random coefficients are assumed to hide. Keep one equation
from each block, always in the same three parts, and give the unknowns of the other parts the value `0`. Then a correct
right-hand side is the sum of the unknowns of its block, and the receiver's rank test recognizes such a word.
-/

noncomputable section

namespace LinearLength
open Complexity Finset Real

variable {F : Type} [Field F] {n k : ℕ} {H : Hypergraph k} {T : LinearCode F H.Edge} {γ σ η τ : ℝ}

/-- A sum over three parts is a sum over all the parts, with the value `0` in the others. -/
theorem Hypergraph.IsPartite.exists_sum_eq {K : Type} [AddCommMonoid K] (partite : H.IsPartite) (p : Fin 3 ↪ Fin k)
    (x : H.Unknown → K) : ∃ x' : H.Unknown → K, ∀ e, ∑ i, x (H.unknown e (p i)) = ∑ j, x' (H.unknown e j) := by
  classical
  have kept (e j) : H.unknown e j ∈ (H.select p).unknownsOf univ ↔ j ∈ univ.map p := by
    simp only [Hypergraph.mem_unknownsOf (H := H.select p), mem_map, mem_univ, true_and]
    exact ⟨fun ⟨_, i, same⟩ => ⟨i, partite _ _ _ _ same⟩, fun ⟨i, same⟩ => ⟨e, i, congrArg _ same⟩⟩
  refine ⟨fun v => if v ∈ (H.select p).unknownsOf univ then x v else 0, fun e => ?_⟩
  simp only [kept, sum_ite_mem, univ_inter, sum_map]

/-- If all coefficients are `1`, then the corank is at least the number of correct equations, less `σ M`. -/
theorem le_corank_of_all_ones [CharP F 2] (partite : H.IsPartite) (multipliers : H.HasMultipliers T γ σ)
    (p : Fin 3 ↪ Fin k) (x : H.Unknown → GF n) {y : H.Edge → Equation (GF n)} (ones : ∀ e i, (y e).1 i = 1) :
    H.M - #(errors (H.select p) x y) - σ * H.M ≤ corank T univ fun e => (y e).2 := by
  classical
  obtain ⟨x', sums⟩ := partite.exists_sum_eq p x
  have large := corank_of_sums F n k H T γ σ multipliers univ (fun e => (y e).2) x' (errors (H.select p) x y)ᶜ
    (subset_univ _) fun e correct => by simpa [ones, sums] using correct
  rwa [card_compl, Nat.cast_sub (card_le_univ _)] at large

theorem coefficient_eq_one {K : Type} [Field K] [Finite K] {H : Triples} {x : H.Unknown → K} {y : H.Edge → Equation K}
    (possible : y ∈ (equationsOf H (.pure 1) η x).support) (e : H.Edge) (i : Fin 3) : (y e).1 i = 1 := by
  obtain ⟨c, coefficients, equation⟩ := Law.mem_support_bind.1 (Law.mem_support_pi.1 possible e)
  obtain ⟨_, -, same⟩ := Law.mem_support_map.1 equation
  simpa [← same] using Law.mem_support_pi.1 coefficients i

/-- The rank test works at any noise rate, by the two halves of Lemma 3.2. There must be room for the errors, for the
dimension `σ M` that the unknowns contribute, for the threshold `τ M`, and for a margin of another `τ M` errors. -/
theorem rankTest_separates [Fintype F] [CharP F 2] (partite : H.IsPartite) (multipliers : H.HasMultipliers T γ σ)
    (p : Fin 3 ↪ Fin k) (nonneg : 0 ≤ η) (pos : 0 < τ) (small : τ ≤ 1 / 2) (room : η + σ + 2 * τ ≤ 1)
    (enough : 2 * logb 2 (Fintype.card F) ≤ n * γ * τ) :
    Separates (H.select p) (.pure (1 : GF n)) η (fun y => τ * H.M ≤ corank T univ fun e => (y e).2)
      (exp (-(2 * τ ^ 2 * H.M))) where
  noisy x := by
    refine (Law.pr_mono_support _ fun y possible rejected => ?_).trans (pr_many_errors (H.select p) _ x nonneg pos.le)
    have large := le_corank_of_all_ones partite multipliers p x (coefficient_eq_one possible)
    show (η + τ) * H.M ≤ _
    linarith [mul_le_mul_of_nonneg_right room H.M.cast_nonneg, not_le.1 rejected]
  random := by
    have uniform : (randomEquations (H.select p) (.pure (1 : GF n))).map (fun y e => (y e).2) = unif (H.Edge → GF n) :=
      (Law.pi_map _ fun _ => Prod.snd).symm.trans (by simp only [randomEquation, Law.prod_map_snd, unif_pi])
    have rate : exp (2 * τ ^ 2) ≤ Fintype.card F :=
      calc exp (2 * τ ^ 2) ≤ 2 := (le_log_iff_exp_le two_pos).1 (by nlinarith [one_sub_inv_le_log_of_pos two_pos])
        _ ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
    calc _ = (unif (H.Edge → GF n)).pr fun z => τ * H.M ≤ corank T univ z := by rw [← uniform, Law.pr_map]
      _ ≤ 1 / Fintype.card F ^ H.M := corank_of_uniform F n k H T γ σ multipliers univ τ pos enough
      _ ≤ 1 / exp (2 * τ ^ 2) ^ H.M := by gcongr
      _ = exp (-(2 * τ ^ 2 * H.M)) := by rw [exp_neg, mul_comm _ (H.M : ℝ), exp_nat_mul, one_div]

/-- **If all the coefficients were `1`, the problem would be easy on the scheme's lists.** The threshold is the
receiver's, `τ = ψ / 4`. -/
theorem easy_with_all_ones : EasyWithAllOnes := by
  intro η nonneg below θ H mem n large
  have clean := ψ_pos below
  have room := ψ_le nonneg below
  have enough := (div_le_iff₀ (by positivity)).1 (enough_bits θ large)
  obtain ⟨c, circuits⟩ := exists_rankTest_circuits (K := GF n) (blocks θ) (Blocks.multipliers θ (2 ^ logh η))
    (Blocks.card_unknown_le θ) (τ := ψ η / 4) (by linarith)
  refine easy_of_select mem (c := c) (a := 2 * (ψ η / 4) ^ 2) (by positivity) fun p m => ?_
  have separates := rankTest_separates (n := n) (τ := ψ η / 4) Blocks.isPartite (θ.hasMultipliers nonneg below m)
    p nonneg (by positivity) (by linarith) (by linarith) (by linarith)
  exact separates.hasTest ((circuits m).comp_proj (by fun_prop))

end LinearLength
