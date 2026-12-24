import Foundations.Circuit.Majority
import Foundations.Math.Sizes

/-! # A permutation from uniform bits

Give every word a random tag, and map it to its rank in the order of the tags. If the tags are distinct, this is a
permutation. -/

noncomputable section
namespace ManyRounds.Generator
open Pke Finset Function Classical

variable {W Tag : Type} [Fintype W] [Fintype Tag] {b : ℕ} (word : (Fin b → F2) ≃ W)

/-- The number of words whose tag comes before that of σ. -/
def rank (tags : W → Tag) (σ : W) : ℕ :=
  #(univ.filter fun σ' => Fintype.equivFin Tag (tags σ') < Fintype.equivFin Tag (tags σ))

/-- The word that spells the rank of σ in binary. -/
def sort (tags : W → Tag) (σ : W) : W := word (bin b (rank tags σ))

theorem sort_comp (tags : W → Tag) (π : Equiv.Perm W) (σ : W) :
    sort word (fun σ => tags (π σ)) σ = sort word tags (π σ) :=
  congrArg (fun k => word (bin b k)) (card_equiv π (by simp))

theorem sort_injective {tags : W → Tag} (distinct : Injective tags) : Injective (sort word tags) := by
  have small (σ : W) : rank tags σ < 2 ^ b := by
    have : Fintype.card W = 2 ^ b := by rw [← Fintype.card_congr word]; simp
    rw [← this, ← card_univ]
    exact card_lt_card ((ssubset_iff_of_subset (subset_univ _)).2 ⟨σ, mem_univ _, by simp⟩)
  have increasing {σ σ' : W} (h : Fintype.equivFin Tag (tags σ) < Fintype.equivFin Tag (tags σ')) :
      rank tags σ < rank tags σ' :=
    card_lt_card ((ssubset_iff_of_subset fun x hx => mem_filter.2 ⟨mem_univ _, lt_trans (mem_filter.1 hx).2 h⟩).2
      ⟨σ, mem_filter.2 ⟨mem_univ _, h⟩, by simp⟩)
  intro σ σ' h
  have same := bin_injOn (small σ) (small σ') (word.injective h)
  exact distinct ((Fintype.equivFin Tag).injective
    (le_antisymm (not_lt.1 fun h => (increasing h).ne same.symm) (not_lt.1 fun h => (increasing h).ne same)))

theorem sort_size [Bits W] [Bits Tag] [Faithful Tag] {B : ℕ} (two : 2 ≤ B) (words : Fintype.card W ≤ B)
    (wordLength : len W ≤ B) (tags : Fintype.card Tag ≤ B) (tagLength : len Tag ≤ B) :
    HasCirc (sort (Tag := Tag) word) (B ^ 9) := by
  have strings : Fintype.card (Fin b → F2) ≤ B := (Fintype.card_congr word).trans_le words
  have digits : b ≤ B := le_trans (by simpa using Nat.lt_two_pow_self.le) strings
  have compare (σ σ' : W) := (HasCirc.table fun p : Tag × Tag =>
    if Fintype.equivFin Tag p.1 < Fintype.equivFin Tag p.2 then (1 : F2) else 0).comp_proj
      (f := fun tags : W → Tag => (tags σ', tags σ)) (by fun_prop)
  refine (HasCirc.pi_const fun σ => ((HasCirc.table word).comp (hasCirc_bin_card univ (fun σ' _ => compare σ σ') b)).congr
    fun tags => congrArg (fun X : Finset W => word (bin b #X)) (by ext; simp)).mono ?_
  simp only [len_prod, len_fun, len_F2, Fintype.card_fin, Fintype.card_prod, card_univ]
  monomial_bound two

end ManyRounds.Generator
