import Mathlib

/-!
# Short sums

The sums of `m` members of a set `P` form the iterated sumset `m • P = P + … + P`. Partition rank takes for `P` the set
of products.
-/

namespace PartitionRank

open Pointwise

variable {M N α : Type} [AddCommGroup M] [AddCommGroup N] {P : Set M} {Q : Set N}

theorem sum_mem_nsmul {s : Finset α} {x : α → M} (h : ∀ a ∈ s, x a ∈ P) : ∑ a ∈ s, x a ∈ s.card • P := by
  simpa using Set.finsetSum_mem_finsetSum s (fun _ => P) x h

/-- An additive map that sends terms to terms preserves their number. -/
theorem map_mem_nsmul {m : ℕ} {x : M} (h : x ∈ m • P) (φ : M → N) (additive : ∀ x y, φ (x + y) = φ x + φ y)
    (term : Set.MapsTo φ P Q) : φ x ∈ m • Q :=
  Set.nsmul_subset_nsmul_left term.image_subset ((Set.image_nsmul (AddMonoidHom.mk' φ additive) P m).le ⟨x, h, rfl⟩)

end PartitionRank
