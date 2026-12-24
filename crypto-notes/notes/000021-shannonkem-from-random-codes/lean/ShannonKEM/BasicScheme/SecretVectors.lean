import Shared.Probability.RandomSubsets
import ShannonKEM.Quantum.Solver.Columns
import ShannonKEM.Statements.BasicScheme
/-!
# Secret vectors

The ones of a secret vector form a uniform set of `t` positions. So does a random permutation of any
fixed set of that size.
-/
noncomputable section
namespace ShannonKEM.KEM.Basic
open Finset Sum Solver
variable {ν : Type} [Fintype ν] [DecidableEq ν] (D : Dimensions)

def indicator (s : Finset ν) : Bits ν := fun j => if j ∈ s then 1 else 0

@[simp] theorem ones_indicator (s : Finset ν) : ones (indicator s) = s := by
  ext j; by_cases h : j ∈ s <;> simp [ones, indicator, h]

theorem indicator_ones (e : Bits ν) : indicator (ones e) = e := ones_injective (ones_indicator _)

/-- The solver treats a matrix as the family of its columns. -/
theorem syndrome_eq_syn {α β : Type} [Fintype α] (C : Matrix (α ⊕ β) α Bit)
    (e : Bits (α ⊕ α)) : syndrome C e = syn (fun c r => C r c) e :=
  funext fun r => congrArg ((e ∘ inl ⧺ (0 : Bits β)) r + ·)
    (combine_apply (e ∘ inr) (fun c r => C r c) r).symm

theorem ex_secretVector (h : ((univ : Finset (Fin D.k ⊕ Fin D.k)).powersetCard D.t).Nonempty)
    (φ : D.Secret → ℝ) : D.secretVector.ex φ = (unifOn _ h).ex fun s => φ (indicator s) := by
  have same : (univ.filter fun e : D.Secret => (ones e).card = D.t) =
      (univ.powersetCard D.t).image indicator := by
    ext e
    simp only [mem_filter, mem_image, mem_powersetCard, mem_univ, subset_univ, true_and]
    exact ⟨fun h => ⟨_, h, indicator_ones e⟩, fun ⟨s, h, same⟩ => by rw [← same, ones_indicator, h]⟩
  have inj : Function.Injective (indicator : _ → D.Secret) := fun s t h => by
    rw [← ones_indicator s, h, ones_indicator]
  simp only [Dimensions.secretVector, hammingNorm_eq_card_ones]
  rw [unif_cond (fun e : D.Secret => (ones e).card = D.t) (by rw [same]; exact h.image _),
    ex_unifOn, ex_unifOn, same, sum_image fun _ _ _ _ h => inj h, card_image_of_injective _ inj]

theorem ex_shuffled {e : D.Secret} (weight : (ones e).card = D.t) (φ : D.Secret → ℝ) :
    ((unif (Equiv.Perm (Fin D.k ⊕ Fin D.k))).ex fun π => φ (e ∘ π.symm)) = D.secretVector.ex φ := by
  have some : ((univ : Finset (Fin D.k ⊕ Fin D.k)).powersetCard (ones e).card).Nonempty :=
    ⟨ones e, mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩
  have moved (π : Equiv.Perm (Fin D.k ⊕ Fin D.k)) : e ∘ π.symm = indicator ((ones e).image π) := by
    refine ones_injective ?_
    rw [ones_indicator]
    ext j
    obtain ⟨i, rfl⟩ := π.surjective j
    simp [ones, π.injective.eq_iff]
  have uniform := congrArg (·.ex fun s => φ (indicator s)) (law_perm_image (ones e) some)
  simp only [moved]
  refine uniform.trans ?_
  rw [ex_secretVector D (weight ▸ some), ex_unifOn, ex_unifOn, weight]

end ShannonKEM.KEM.Basic
