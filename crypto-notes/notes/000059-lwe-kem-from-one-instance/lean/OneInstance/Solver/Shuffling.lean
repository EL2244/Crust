import OneInstance.Solver.Trials
import Shared.Probability.Basic
import Shared.Probability.RandomSubsets

/-!
# Shuffling gives a new solution (Section 2.1)

Shuffles can be composed and undone. So a uniform shuffle turns any one secret vector into a uniform one.
-/

noncomputable section
namespace OneInstance

section
variable {ι F : Type} [InvolutiveNeg F]

/-- The shuffle `σ` after the shuffle `τ`. -/
def Shuffle.after (σ τ : Shuffle ι) : Shuffle ι := (τ.1 * σ.1, fun i => xor (σ.2 i) (τ.2 (σ.1 i)))

theorem shuffle_after (σ τ : Shuffle ι) (e : ι → F) : shuffle (Shuffle.after σ τ) e = shuffle σ (shuffle τ e) := by
  funext i
  cases outer : σ.2 i <;> cases inner : τ.2 (σ.1 i) <;> simp [shuffle, Shuffle.after, outer, inner]

theorem shuffle_left_cancel (σ : Shuffle ι) {e e' : ι → F} : shuffle σ e = shuffle σ e' ↔ e = e' := by
  refine ⟨fun same => funext fun j => ?_, congrArg _⟩
  obtain ⟨i, rfl⟩ := σ.1.surjective j
  cases sign : σ.2 i <;> simpa [shuffle, sign] using congrFun same i

variable [Finite ι]

/-- A uniform shuffle after a fixed one is uniform. -/
theorem law_uniform_after (τ : Shuffle ι) : law (fun σ => Shuffle.after σ τ) = unif (Shuffle ι) := by
  refine law_bijective (Finite.injective_iff_bijective.1 ?_)
  rintro ⟨π, s⟩ ⟨π', s'⟩ same
  obtain rfl : π = π' := mul_left_cancel (a := τ.1) (congrArg Prod.fst same)
  exact Prod.ext rfl (funext fun i => by simpa [Shuffle.after] using congrFun (congrArg Prod.snd same) i)

/-- A fixed shuffle after a uniform one is uniform. -/
theorem law_after_uniform (τ : Shuffle ι) : law (fun σ => Shuffle.after τ σ) = unif (Shuffle ι) := by
  refine law_bijective (Finite.injective_iff_bijective.1 ?_)
  rintro ⟨π, s⟩ ⟨π', s'⟩ same
  refine Prod.ext (mul_right_cancel (b := τ.1) (congrArg Prod.fst same)) (funext fun j => ?_)
  obtain ⟨i, rfl⟩ := τ.1.surjective j
  simpa [Shuffle.after] using congrFun (congrArg Prod.snd same) i

end

namespace Parameters
variable (P : Parameters)
open Classical

private theorem Ω_nonempty : (Finset.univ.filter (· ∈ P.Ω)).Nonempty :=
  ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, (1, fun _ => false), rfl⟩⟩

theorem mass_uniformSecret {e : P.Pair} (secret : e ∈ P.Ω) : P.uniformSecret.mass e = 1 / Nat.card P.Ω := by
  rw [uniformSecret, unif_cond _ P.Ω_nonempty, mass_unifOn, ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_univ _, secret⟩),
    ← Fintype.card_subtype, Nat.card_eq_fintype_card]

/-- A uniform shuffle of any one secret vector is a uniform secret vector. -/
theorem law_shuffle {e : P.Pair} (secret : e ∈ P.Ω) : law (fun σ => shuffle σ e) = P.uniformSecret := by
  obtain ⟨τ, rfl⟩ := secret
  -- The starting point does not matter, so start from the list `L`.
  simp only [← shuffle_after]
  rw [law_comp (law_uniform_after τ) fun σ => shuffle σ (P.pairOfList P.L), uniformSecret, unif_cond _ P.Ω_nonempty]
  -- Every secret vector is then as likely as `L` itself.
  have likely : ∀ e ∈ P.Ω, (law fun σ => shuffle σ (P.pairOfList P.L)).mass e
      = (law fun σ => shuffle σ (P.pairOfList P.L)).mass (P.pairOfList P.L) := by
    rintro _ ⟨τ, rfl⟩
    rw [Law.mass_def, Law.mass_def, pr_law, pr_law, ← pr_unif_comp (law_after_uniform τ)]
    exact Law.pr_congr _ fun σ => by simp only [shuffle_after, shuffle_left_cancel]
  refine Law.eq_unifOn_of_mass_eq _ (fun e h => Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_support_law.1 h⟩) ?_
  intro a ha b hb
  rw [likely a (Finset.mem_filter.1 ha).2, likely b (Finset.mem_filter.1 hb).2]

/-- In particular, a uniform secret vector is a uniform shuffle of `L`. -/
theorem uniformSecret_eq : P.uniformSecret = law fun σ => shuffle σ (P.pairOfList P.L) :=
  (P.law_shuffle (e := P.pairOfList P.L) ⟨(1, fun _ => false), funext fun i => by simp [shuffle]⟩).symm

end Parameters
end OneInstance
