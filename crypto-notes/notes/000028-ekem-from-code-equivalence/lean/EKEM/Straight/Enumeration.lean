import EKEM.Straight.Filter
import EKEM.Straight.Duals
import Shared.LinearAlgebra.Subspaces

/-! # Listing the elements of a set, and the basis of a subspace -/

noncomputable section
namespace EKEM
open Complexity Finset Module

variable {α β V W : Type} [Bits α] [Bits β] [AddCommGroup V] [Module F V] [Bits V] [Coordinates V]
  [AddCommGroup W] [Module F W] [Bits W] [Coordinates W] {s t u m k l : ℕ}

theorem sort_eq_filter (S : Finset (Fin m)) : S.sort = (List.finRange m).filter (· ∈ S) := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm) (S.pairwise_sort _)
    ((List.pairwise_le_finRange m).filter _) ?_
  exact (List.perm_ext_iff_of_nodup (S.sort_nodup _) ((List.nodup_finRange m).filter _)).2 (by simp)

namespace Straight
variable {S S' : α → Finset (Fin m)}

/-- The first `k` of the values at the elements of a set. -/
theorem listed {v : α → Fin m → β} (hS : Straight S s) (hv : Straight v t) (d : β) (k : ℕ)
    (hm : m < 2 ^ 15 := by add_up) (hk : k ≤ 2 ^ 15 := by add_up) :
    Straight (fun x (j : Fin k) => ((S x).sort.map (v x)).getD j d) (s + t + (2 ^ 18 * len β + 2 ^ 26)) :=
  ((filter (p := fun x i => i ∈ S x) hS hv d k 15 hm hk).congr (by simp only [sort_eq_filter, implies_true])).mono
    (by rw [filterCost]; omega)

theorem along [Nonempty β] {v : α → Fin m → β} (hS : Straight S s) (hv : Straight v t) (card : ∀ x, #(S x) = k)
    (hm : m < 2 ^ 15 := by add_up) (hk : k ≤ 2 ^ 15 := by add_up) :
    Straight (fun x j => v x ((S x).orderEmbOfFin (card x) j)) (s + t + (2 ^ 18 * len β + 2 ^ 26)) :=
  (hS.listed hv (Classical.arbitrary β) k hm hk).congr fun x => by simp [orderEmbOfFin_apply, card x]

theorem submatrix {M : α → Fin m → Fin m → F} (hM : Straight M u) (hS : Straight S s) (hS' : Straight S' t)
    (card : ∀ x, #(S x) = k) (card' : ∀ x, #(S' x) = l) (hm : m < 2 ^ 15 := by add_up) (hk : k ≤ 2 ^ 15 := by add_up)
    (hl : l ≤ 2 ^ 15 := by add_up) :
    Straight (fun x i j => M x ((S x).orderEmbOfFin (card x) i) ((S' x).orderEmbOfFin (card' x) j))
      (s + t + u + 2 ^ 37) :=
  ((hS'.along ((hS.along hM card hm hk).then_free fun M (j : Fin m) (i : Fin k) => M i j) card' hm hl).then_free
    fun M (i : Fin k) (j : Fin l) => M j i).mono (by add_up)

theorem compl (hS : Straight S s) : Straight (fun x => (S x)ᶜ) (s + (2 * m + 2)) :=
  (finset ((map (f := fun x i => i ∈ S x) hS Not).congr (by simp))).mono (by add_up)

/-- A linear map that follows one formula on the coordinates in a set, and another elsewhere. -/
theorem piecewise (hS : Straight S s) (L : Finset (Fin m) → V →ₗ[F] Fin m → F) (f g : V → Fin m → F)
    (eq : ∀ S v j, L S v j = if j ∈ S then f v j else g v j) : Straight (fun x => L (S x)) (s + dim V * (m * 19)) := by
  classical
  have entry (v j) : Straight (fun S => L S v j) 19 :=
    (((free fun S : Finset (Fin m) => j ∈ S).small fun p => if p then f v j else g v j).congr fun S => by
      by_cases h : j ∈ S <;> simp [eq, h]).mono (by add_up)
  exact (linearMap (f := L) (vector fun i => vector (entry (unit i)))).comp hS

end Straight

/-- The first `k` rows of the echelon basis. -/
def basisRows (k : ℕ) (C : Submodule F V) (j : Fin k) : V := ((pivots (asCode C)).sort.map (generators C)).getD j 0

theorem span_basisRows {C : Submodule F V} (h : finrank F C ≤ k) :
    Submodule.span F (Set.range (basisRows k C)) = C := by
  have few : #(pivots (asCode C)) ≤ k := by
    rwa [card_pivots, asCode, ← Submodule.map_equiv_eq_comap_symm, LinearEquiv.finrank_map_eq]
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_))
    ((span_generators C).ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)))
  · rw [basisRows, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (pivots (asCode C)).sort[j.val]?
    exacts [C.zero_mem, generators_mem C _]
  by_cases hi : i ∈ pivots (asCode C)
  · obtain ⟨j, lt, eq⟩ := List.getElem_of_mem ((mem_sort (· ≤ ·)).2 hi)
    refine Submodule.subset_span ⟨⟨j, by rw [length_sort] at lt; omega⟩, ?_⟩
    simp [basisRows, List.getElem?_eq_getElem lt, eq]
  · simp [generators, echelonRow_of_notMem hi]

namespace Straight
variable {C : α → Submodule F V}

theorem pivots (hC : Straight C s) : Straight (fun x => pivots (asCode (C x))) (s + (7 * dim V + 64)) := by
  refine (finset (((hC.generators.toCoords.then_free fun g i => g i i).map (· ≠ 0)).congr fun x =>
    funext fun i => ?_)).mono (by add_up)
  by_cases hi : i ∈ EKEM.pivots (asCode (C x))
  · simp [generators_pivot i hi, hi]
  · simp [EKEM.generators, echelonRow_of_notMem hi, hi]

theorem basisRows (hC : Straight C s) (k : ℕ) (hV : dim V < 2 ^ 15 := by add_up) (hk : k ≤ 2 ^ 15 := by add_up) :
    Straight (fun x => basisRows k (C x)) (s + 2 ^ 36) := by
  have input := free fun C : Submodule F V => C
  exact ((input.pivots.listed input.generators 0 k hV hk).comp hC).mono (by rw [Coordinates.len_eq (V := V)]; omega)

/-- The image of a subspace of small dimension is cheaper. -/
theorem mapSmall {f : α → V →ₗ[F] W} (hC : Straight C s) (hf : Straight f t) (small : ∀ x, finrank F (C x) ≤ k)
    (hV : dim V < 2 ^ 15 := by add_up) (hk : k ≤ 2 ^ 15 := by add_up) :
    Straight (fun x => (C x).map (f x)) (s + 2 ^ 36 + t + productCost k (dim V) (dim W) + eliminationCost k (dim W)) :=
  ((hf.applyMany (hC.basisRows k hV hk)).span (by omega)).congr fun x => by
    conv_rhs => rw [← span_basisRows (small x), Submodule.map_span, ← Set.range_comp]
    rfl

end Straight

end EKEM
