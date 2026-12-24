import OneInstance.Scheme.Loss
import OneInstance.Scheme.Sorting
import OneInstance.Solver.SecretVectors
import OneInstance.Solver.Shuffling
import Shared.Probability.Coupling

/-!
# The sampler (Lemma 7.1)

Sample is a shuffle of the list `L` whose order is only close to uniform. Its statistical distance from uniform would
overwhelm the probabilities that matter here. But we need only upper bounds, and those lose just the factor `ρ`.
-/

namespace OneInstance
namespace Parameters
variable {P : Parameters}

/-- Sample shuffles `L` with uniform signs, and with the order that sorts uniform numbers. -/
theorem sample_eq (listed : P ∈ sets) :
    P.sample = (law fun numbers : Fin (P.n + P.n) → Fin (2 ^ 30) => Tuple.sort numbers).bind fun π =>
      law fun signs => shuffle (finSumFinEquiv.symm.permCongr π, signs) (P.pairOfList P.L) := by
  obtain ⟨entry, list, -⟩ := exists_entries listed
  rw [law_bind]
  refine Law.bind_congr _ fun numbers => Law.bind_congr _ fun signs => congrArg Law.pure ?_
  simp only [list]
  rw [mergeSort_zip, pairOfList_ofFn, pairOfList_ofFn]
  funext i
  simp [shuffle]

/-- Sample outputs a secret vector. -/
theorem mem_Ω_of_sampled (listed : P ∈ sets) {e : P.Pair} (sampled : e ∈ P.sample.support) : e ∈ P.Ω := by
  rw [sample_eq listed, Law.mem_support_bind] at sampled
  obtain ⟨π, -, signed⟩ := sampled
  obtain ⟨signs, rfl⟩ := mem_support_law.1 signed
  exact ⟨_, rfl⟩

/-- The mean of a nonnegative function of its output is at most `ρ` times the mean for a uniform secret vector. -/
theorem sample_ex_le (listed : P ∈ sets) {φ : P.Pair → ℝ} (nonneg : ∀ e, 0 ≤ φ e) :
    P.sample.ex φ ≤ P.ρ * P.uniformSecret.ex φ := by
  rw [sample_eq listed, Law.ex_bind]
  refine (Law.ex_le_mul_ex_of_mass_le mass_sort_le fun π => Law.ex_nonneg _ _ nonneg).trans_eq ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, uniformSecret_eq, ex_law, ex_unif_pair,
    ← ex_unif_equiv (finSumFinEquiv (m := P.n) (n := P.n)).symm.permCongr]
  rfl

theorem sample_pr_le (listed : P ∈ sets) (E : P.Pair → Prop) : P.sample.pr E ≤ P.ρ * P.uniformSecret.pr E :=
  sample_ex_le listed fun e => by split_ifs <;> norm_num

end Parameters

/-- **Lemma 7.1 (the sampler).** -/
theorem sampler : Sampler := by
  refine ⟨fun P listed e sampled => ?_, ρ₁_pow_le, ρ₂_pow_le, ρ₃_pow_le⟩
  have secret := Parameters.mem_Ω_of_sampled listed sampled
  rw [div_eq_mul_one_div, ← P.mass_uniformSecret secret]
  exact ⟨secret, Parameters.sample_pr_le listed _⟩

end OneInstance
