import HypercubeSlicing.Statements
import HypercubeSlicing.Slicing.HiddenEdges
import HypercubeSlicing.Slicing.SmallSpread
import Shared.LinearAlgebra.Logb

/-!
# The proof of Theorem 1.1 (Section 3.3)

By Lemmas 3.1 and 3.2, the chance that all exponents are positive and the edge in direction `i` at the random vertex is
sliced is at most a constant times the expected influence of the `i`th coordinate. The influences sum to at most four times
the degree, and with coin tosses for the exponents the degree is at most `m ⌈log (64 m)⌉`.
-/

namespace HypercubeSlicing

open Finset Real

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {ℓ : Fin m → Hyperplane ι} {ν : Law (Fin m → ℕ)}

/-- One direction: the two lemmas together. -/
theorem pr_sliced_le (hℓ : MissesVertices ℓ) (hν : Admissible ν) (i : ι) :
    (experiment ℓ ν).pr (fun (k, x) => AllPositive k ∧ Sliced ℓ x i) ≤ 12 * ν.ex fun k => Inf i (P ℓ k) :=
  calc _ ≤ (experiment ℓ ν).pr (fun (k, x) => AllPositive k ∧ ¬SmallSpread ℓ i k ∧ Sliced ℓ x i) +
          ν.pr (fun k => AllPositive k ∧ SmallSpread ℓ i k) := by
        rw [← pr_experiment_exponents ℓ ν]
        exact Law.pr_le_add _ fun (k, x) => by tauto
    _ ≤ _ := by linarith [pr_sliced_of_large_spread_le hℓ hν i, pr_smallSpread_le hℓ hν i]

/-- All directions: the influences have a small sum. -/
theorem sum_pr_sliced_le (hℓ : MissesVertices ℓ) (hν : Admissible ν) :
    ∑ i, (experiment ℓ ν).pr (fun (k, x) => AllPositive k ∧ Sliced ℓ x i) ≤ 48 * expectedDegree ν :=
  calc _ ≤ ∑ i, 12 * ν.ex fun k => Inf i (P ℓ k) := sum_le_sum fun i _ => pr_sliced_le hℓ hν i
    _ = 12 * ν.ex fun k => ∑ i, Inf i (P ℓ k) := by rw [Law.ex_sum, mul_sum]
    _ ≤ 12 * ν.ex fun k => 4 * ∑ g, (k g : ℝ) := by
      gcongr with k
      exact_mod_cast sum_Inf_le (degreeLE_P ℓ k)
    _ = 48 * expectedDegree ν := by rw [Law.ex_const_mul, expectedDegree]; ring

/-- The best vertex is at least as good as the random one, conditioned on the exponents being positive. -/
theorem exists_vertex_of_missesVertices (hℓ : MissesVertices ℓ) (hν : Admissible ν) :
    ∃ x, slicedEdgesAt ℓ x ≤ 49 * expectedDegree ν := by
  classical
  obtain ⟨x₀, best⟩ := Finite.exists_min (slicedEdgesAt ℓ)
  have average : ν.pr AllPositive * slicedEdgesAt ℓ x₀ ≤
      ∑ i, (experiment ℓ ν).pr (fun (k, x) => AllPositive k ∧ Sliced ℓ x i) := by
    rw [← pr_experiment_exponents ℓ ν, Law.pr_eq, ← Law.ex_mul_const, ← Law.ex_card_filter]
    refine Law.ex_mono _ fun (k, x) => ?_
    by_cases hk : AllPositive k
    · simpa [hk, slicedEdgesAt] using best x
    · simp [hk]
  have nonneg : (0 : ℝ) ≤ slicedEdgesAt ℓ x₀ := Nat.cast_nonneg _
  exact ⟨x₀, by linarith [sum_pr_sliced_le hℓ hν, mul_le_mul_of_nonneg_right hν.positive nonneg]⟩

end

/-- The same for any hyperplanes, after moving them off the vertices. -/
theorem admissible_exponents_find_vertex : AdmissibleExponentsFindVertex := by
  intro n m ℓ ν hν
  choose ℓ' misses keeps using fun g => (ℓ g).exists_off_vertices
  obtain ⟨x, few⟩ := exists_vertex_of_missesVertices misses hν
  have : slicedEdgesAt ℓ x ≤ slicedEdgesAt ℓ' x := card_le_card fun i => by
    simp only [mem_filter, mem_univ, true_and]
    exact Exists.imp fun g => keeps g x i
  exact ⟨x, (Nat.cast_le.2 this).trans few⟩

theorem admissible_exponents_exist : AdmissibleExponentsExist := fun m =>
  ⟨coinTosses m _, admissible_coinTosses (le_pow_natCeil_logb one_lt_two _), expectedDegree_coinTosses_le m _⟩

/-- **Theorem 1.1(a).** -/
theorem vertex_on_few_sliced_edges : VertexOnFewSlicedEdges := by
  intro n m ℓ
  obtain ⟨ν, admissible, degree⟩ := admissible_exponents_exist m
  obtain ⟨x, few⟩ := admissible_exponents_find_vertex n m ℓ ν admissible
  have : (slicedEdgesAt ℓ x : ℝ) ≤ 49 * m * ⌈logb 2 (64 * m)⌉₊ := by linarith
  exact ⟨x, mod_cast this⟩

theorem two_le_ceil_log {n : ℕ} (hn : 3 ≤ n) : 2 ≤ ⌈logb 2 n⌉₊ :=
  Nat.lt_ceil.2 ((lt_logb_iff_pow_lt one_lt_two (Nat.cast_pos.2 (by omega))).2 (mod_cast hn))

/-- **Theorem 1.1(b),** because every vertex has `n` edges. -/
theorem many_hyperplanes_needed : ManyHyperplanesNeeded := by
  intro n m ℓ hn every
  have two := two_le_ceil_log hn
  suffices n ≤ 49 * m * ⌈logb 2 n⌉₊ from
    div_le_of_le_mul₀ (by positivity) m.cast_nonneg (by rw [← mul_assoc, mul_comm (m : ℝ)]; exact mod_cast this)
  obtain ⟨x, few⟩ := vertex_on_few_sliced_edges n m ℓ
  obtain small | large := le_or_gt (64 * m) n
  · calc n = slicedEdgesAt ℓ x := by simp [slicedEdgesAt, every x]
      _ ≤ 49 * m * ⌈logb 2 (64 * m)⌉₊ := few
      _ ≤ 49 * m * ⌈logb 2 n⌉₊ :=
        Nat.mul_le_mul_left _ (Nat.ceil_mono (mod_cast logb_natCast_le_logb_natCast one_le_two small))
  · calc n ≤ 49 * m * 2 := by omega
      _ ≤ 49 * m * ⌈logb 2 n⌉₊ := Nat.mul_le_mul_left _ two

end HypercubeSlicing
