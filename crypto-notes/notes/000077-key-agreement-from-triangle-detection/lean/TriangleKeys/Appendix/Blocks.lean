import TriangleKeys.Appendix.BorderRank
import TriangleKeys.Appendix.Directions
import Shared.LinearAlgebra.Logb

/-!
# Matrix products inside a tensor

The laser method does nothing to a tensor but set variables to zero. A *block* says which variables are kept. Sides of
products and numbers of summands are given by their logarithms, so that they add up in a tensor product.
-/

noncomputable section
namespace TriangleKeys.Appendix
open Finset Real

/-- A set of variables in each direction. -/
abbrev Block (V : Type) : Type := Fin 3 → V → Prop

namespace Tensor
variable {V : Type} (T : Tensor V)

/-- The block contains a matrix product whose `j`-th side is at least `2 ^ ℓ j`. A variable of the direction `j` has a row
from the side `j + 1` and a column from the side `j + 2`, and three variables form a monomial exactly if their rows are
their columns. -/
def HasProduct (B : Block V) (ℓ : Fin 3 → ℝ) : Prop :=
  ∃ (I : Type) (sides : Fin 3 → Finset I) (entry : Fin 3 → I → I → V), (∀ j, (2 : ℝ) ^ ℓ j ≤ #(sides j)) ∧
    ∀ row column : Fin 3 → I, (∀ j, row j ∈ sides j) → (∀ j, column j ∈ sides j) →
      let v j := entry j (row (j + 1)) (column (j + 2))
      (∀ j, B j (v j)) ∧ (T v ↔ row = column)

/-- The tensor contains a direct sum of at least `2 ^ η` such products: no monomial takes its variables from different
blocks. -/
def Yields (η : ℝ) (ℓ : Fin 3 → ℝ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (block : σ → Block V), (2 : ℝ) ^ η ≤ Fintype.card σ ∧ (∀ s, T.HasProduct (block s) ℓ) ∧
    ∀ v, T v → ∀ s : Fin 3 → σ, (∀ j, block (s j) j (v j)) → ∀ j, s j = s 0

variable {T} {B B' : Block V} {ℓ ℓ' : Fin 3 → ℝ} {η : ℝ}

theorem HasProduct.mono (product : T.HasProduct B ℓ) (larger : ∀ j v, B j v → B' j v) (shorter : ∀ j, ℓ' j ≤ ℓ j) :
    T.HasProduct B' ℓ' := by
  obtain ⟨I, sides, entry, long, monomials⟩ := product
  exact ⟨I, sides, entry, fun j => (rpow_le_rpow_of_exponent_le one_le_two (shorter j)).trans (long j),
    fun row column rows columns => (monomials row column rows columns).imp_left fun kept j => larger j _ (kept j)⟩

theorem Yields.mono (yields : T.Yields η ℓ) (shorter : ∀ j, ℓ' j ≤ ℓ j) : T.Yields η ℓ' := by
  obtain ⟨σ, finite, block, many, products, direct⟩ := yields
  exact ⟨σ, finite, block, many, fun s => (products s).mono (fun _ _ => id) shorter, direct⟩

/-- In a tensor product of matrix products, the sides multiply. -/
theorem HasProduct.pi {N : ℕ} {B : Fin N → Block V} {ℓ : Fin N → Fin 3 → ℝ} (products : ∀ t, T.HasProduct (B t) (ℓ t)) :
    (T.pow N).HasProduct (fun j v => ∀ t, B t j (v t)) fun j => ∑ t, ℓ t j := by
  choose I sides entry long monomials using products
  refine ⟨∀ t, I t, fun j => Fintype.piFinset (sides · j), fun j r c t => entry t j (r t) (c t), fun j => ?_,
    fun row column rows columns => ?_⟩
  · rw [rpow_sum_of_pos two_pos, Fintype.card_piFinset, Nat.cast_prod]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun t _ => long t j
  · have factor (t : Fin N) := monomials t (row · t) (column · t) (fun j => Fintype.mem_piFinset.1 (rows j) t)
      fun j => Fintype.mem_piFinset.1 (columns j) t
    refine ⟨fun j t => (factor t).1 j, (forall_congr' fun t => (factor t).2).trans ?_⟩
    simp only [funext_iff]
    exact forall_comm

/-- Monomials that have the one variable `z` in the direction `j`, and share no other variable, form a matrix product whose
`j`-th side is their number. -/
theorem hasProduct_of_matching (j : Fin 3) (z : V) {partner : V → V} (injective : Function.Injective partner)
    (monomials : ∀ v : Fin 3 → V, v j = z → (T v ↔ v (j + 2) = partner (v (j + 1)))) {s : Finset V} (pos : 0 < #s)
    (kept : ∀ y ∈ s, B j z ∧ B (j + 1) y ∧ B (j + 2) (partner y)) : T.HasProduct B (cyclic j (logb 2 #s) 0 0) := by
  refine ⟨V, cyclic j s {z} {z}, fun k r c => cyclic j z c (partner r) k, ?_, fun row column rows columns => ?_⟩
  · simp [forall_directions j, two_rpow_logb (Nat.cast_pos.2 pos)]
  simp only [forall_directions j, cyclic_first, cyclic_second, cyclic_third, mem_singleton] at rows columns
  refine ⟨?_, (monomials _ (by simp)).trans ?_⟩
  · simp [forall_directions j, kept _ rows.1, kept _ columns.1]
  · simp [funext_iff, forall_directions j, rows, columns, injective.eq_iff]

end TriangleKeys.Appendix.Tensor
