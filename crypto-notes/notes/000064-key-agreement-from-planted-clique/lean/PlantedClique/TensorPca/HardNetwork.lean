import PlantedClique.TensorPca.HardNetwork.Solver
import PlantedClique.Statements

/-!
# Section 14.6. A network whose contraction is hard

Suppose that, for every network on `k` nodes, some test of size `m ^ C` has a noticeable correlation with its
contraction. We solve tensor PCA of order three at a small constant fraction of the threshold, with a circuit whose size
has an exponent that does not depend on `k`. For large `k` this contradicts (Near-threshold). The solver averages over
very many networks, to all of which the secret contributes equally, while the noise does not.

The four steps are those of the paper's Lemma 14.10. But the paper argues on Gaussian tensors, and we argue on signs, so
that the first step is that of Theorem 10.9. The files of the folder are best read in this order.

| Files | What they show |
|-|-|
| `Gaussians` | It is enough to find a network that is hard on signs. |
| `Secrets`, `AffineSigns`, `Copies` | A solver can split its instance into `k` independent tensors of signs. |
| `FaintSpikes`, `Estimate` | Step 1. The tests estimate every contraction of these tensors. |
| `OpenNetworks`, `Closing`, `PartialEstimate` | Step 2. So they estimate the average of the partial contractions. |
| `Terms`, `Average`, `WarmStart` | Step 3. That average is correlated with the secret. |
| `PowerIteration`, `Finish` | Step 4. The last tensor and power iteration give the secret. |
| `Solver` | These steps together. |
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Filter

/-- **Lemma 14.10,** for every large side `m`, and with the correlation `1 / m ^ C` in place of `1 / m`. -/
theorem exists_hard_network (odd : HardAtOddOrders) (near : HardNearThreshold) (C : ℕ) :
    ∃ k ≥ 16, Even k ∧ ∀ᶠ m : ℕ in atTop, ∃ H : Network k, H.HardOnGaussians m (m ^ C) := by
  obtain ⟨C', solvable⟩ := Pca.HardNetwork.pcaSolvable_of_no_hard_network odd (C + 2)
  obtain ⟨ε, pos, weak, unsolvable⟩ := near C'
  obtain ⟨k, many, even, solvable⟩ := solvable ε pos weak
  have : NeZero k := ⟨by omega⟩
  refine ⟨k, many, even, ?_⟩
  filter_upwards [solvable, unsolvable, Network.hardOnGaussians_of_signs k C] with m solvable unsolvable gaussians
  obtain ⟨H, hard⟩ := not_forall_not.1 (mt solvable unsolvable)
  exact ⟨H, gaussians H hard⟩

/-- **Lemma 14.10,** for tests on real inputs. The proof of security uses it in this form, and needs `k ≥ 16`. -/
theorem Pca.exists_network_hard_for_tests (odd : HardAtOddOrders) (near : HardNearThreshold) (C : ℕ) :
    ∃ k ≥ 16, Even k ∧ ∀ᶠ m : ℕ in atTop, ∃ H : Network k, ∀ F : (Fin k × Triple m → ℝ) → ℝ, RealTest m C F →
      |(gaussian _).ex fun z => F z * H.contraction z| ≤ 1 / m := by
  obtain ⟨k, many, even, hard⟩ := exists_hard_network odd near (4 * C + 1)
  have few : ∀ᶠ m : ℕ in atTop, m + k * m ^ 3 + 2 ≤ m ^ 4 := by growth
  refine ⟨k, many, even, ?_⟩
  filter_upwards [hard, few, eventually_gt_atTop 0] with m ⟨H, hard⟩ few pos
  refine ⟨H, fun F test => (hard F test.measurable fun a => ?_).trans ?_⟩
  · refine (test.tossable _ (fun y x => a x * y x) (by fun_prop)).mono ?_
    rw [pow_succ, pow_mul]
    exact (Nat.pow_le_pow_left (by simpa using few) C).trans (Nat.le_mul_of_pos_right _ pos)
  · gcongr
    exact Nat.le_self_pow (by omega) m

/-- **Lemma 14.10,** as printed. -/
theorem some_contraction_is_hard : SomeContractionIsHard := by
  intro odd near C _
  obtain ⟨K, isTest⟩ := Pca.realTest_of_circuit C
  obtain ⟨k, many, even, hard⟩ := Pca.exists_network_hard_for_tests odd near K
  refine ⟨k, by omega, even, ?_⟩
  filter_upwards [(tendsto_pow_atTop (n := 30 * k ^ 2) (by positivity)).eventually hard] with n ⟨H, hard⟩
  exact ⟨H, fun f circuit bounded => hard f (isTest _ _ f circuit bounded)⟩

end PlantedClique
