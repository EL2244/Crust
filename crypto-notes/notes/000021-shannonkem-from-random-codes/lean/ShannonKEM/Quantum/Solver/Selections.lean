import ShannonKEM.Quantum.Solver.Columns
import Shared.Probability.RandomSubsets
/-!
# Random selections

A uniform selection shows the test any given vector of weight `t` with probability `1 / C(n, t)`,
wherever the errors are.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Finset Function
variable {ι ν : Type}

/-- The selection omits no error. -/
def Complete (σ : ι → ν) (e : Bits ν) : Prop := ∀ j, e j = 1 → ∃ i, σ i = j

open Classical in
/-- The rate that a selection would ideally have, if uniform inputs have the rate `a` and the syndromes
of `f` have the rate `ideal f`. -/
def idealRate (a : ℝ) (ideal : Bits ι → ℝ) (e : Bits ν) (σ : ι ↪ ν) : ℝ :=
  if Complete σ e then ideal (e ∘ σ) else a

variable [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν] {t : ℕ}

/-- There is a random selection under which the errors fall on a uniform set of places. -/
theorem exists_selection (fits : Fintype.card ι ≤ Fintype.card ν) (a : ℝ) (ideal : Bits ι → ℝ) :
    ∃ μ : Law (ι ↪ ν), ∀ (e : Sparse ν t) (φ : ℝ → ℝ), φ 0 = 0 →
      μ.ex (fun σ => φ (idealRate a ideal e.1 σ - a)) =
        (∑ f : Sparse ι t, φ (ideal f.1 - a)) / (Fintype.card ν).choose t := by
  obtain ⟨σ⟩ := Embedding.nonempty_of_card_le fits
  refine ⟨law fun π : Equiv.Perm ν => σ.trans π.symm.toEmbedding, ?_⟩
  rintro ⟨e, rfl⟩ φ zero
  have nonempty : (univ.powersetCard (ones e).card : Finset (Finset ν)).Nonempty :=
    ⟨ones e, mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩
  have mem (π : Equiv.Perm ν) (j : ν) : j ∈ (ones e).image π ↔ e (π.symm j) = 1 := by
    simp [← Equiv.eq_symm_apply]
  have complete (π : Equiv.Perm ν) :
      Complete (σ.trans π.symm.toEmbedding) e ↔ (ones e).image π ⊆ univ.map σ := by
    simp [Complete, image_subset_iff, Equiv.symm_apply_eq]
  -- A complete selection shows one vector, and any other shows none.
  have shown (π : Equiv.Perm ν) : φ (idealRate a ideal e (σ.trans π.symm.toEmbedding) - a) =
      ∑ f : Sparse ι (ones e).card,
        if (ones e).image π = (ones f.1).map σ then φ (ideal f.1 - a) else 0 := by
    rw [idealRate]
    split_ifs with h
    · have image : (ones e).image π = (ones (e ∘ σ.trans π.symm.toEmbedding)).map σ := by
        ext j
        rw [Finset.mem_map]
        constructor
        · intro hj
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ((complete π).1 h hj)
          exact ⟨i, mem_filter.2 ⟨mem_univ _, (mem π _).1 hj⟩, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact (mem π _).2 (mem_filter.1 hi).2
      have weight : (ones (e ∘ σ.trans π.symm.toEmbedding)).card = (ones e).card := by
        rw [← card_map σ, ← image, card_image_of_injective _ π.injective]
      rw [Fintype.sum_eq_single (⟨_, weight⟩ : Sparse ι _) fun f ne => ite_eq_right fun same =>
        ne (Subtype.ext (ones_injective (Finset.map_injective σ (same.symm.trans image)))), ite_eq_left image]
    · rw [sub_self, zero]
      refine (Finset.sum_eq_zero fun f _ => ite_eq_right fun same => h ((complete π).2 ?_)).symm
      exact same ▸ map_subset_map.2 (subset_univ _)
  refine (Law.ex_congr (unif (Equiv.Perm ν)) shown).trans ?_
  rw [Law.ex_sum, sum_div]
  refine Finset.sum_congr rfl fun f _ => ?_
  have mass := mass_unifOn _ nonempty ((ones f.1).map σ)
  rw [ite_eq_left (mem_powersetCard.2 ⟨subset_univ _, (card_map _).trans f.2⟩), card_powersetCard,
    ← law_perm_image] at mass
  rw [Law.ex_ite, mul_zero, add_zero, ← one_div_mul_eq_div]
  exact congrArg (· * _) mass

end ShannonKEM.KEM.Solver
