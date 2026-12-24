import SecretSBoxes.Definitions

/-!
# MDS mixing is admissible

An MDS matrix has no zero entry, because its entries are its submatrices of size 1. Nor has its inverse, because of its
submatrices of size `K - 1`.
-/

namespace SecretSBoxes.Cipher
open Matrix

variable {K w : ℕ} {L : Column K w ≃+ Column K w}

/-- For a linear map it is enough that no entry has a kernel. -/
theorem entriesInvertible_of_kernel (h : ∀ i j v, L (Pi.single j v) i = 0 → v = 0) : EntriesInvertible L :=
  fun i j => Finite.injective_iff_bijective.1 fun u v (same : L _ i = L _ i) =>
    sub_eq_zero.1 (h i j _ (by rw [Pi.single_sub, map_sub, Pi.sub_apply, same, sub_self]))

theorem IsMDS.entriesInvertible (mds : IsMDS L) : EntriesInvertible L := by
  obtain ⟨F, _, read, A, minors, multiplies⟩ := mds
  refine entriesInvertible_of_kernel fun i j v zero => ?_
  let just (l : Fin K) : Fin 1 ↪ Fin K := ⟨fun _ => l, fun _ _ _ => Subsingleton.elim _ _⟩
  have entry : A i j ≠ 0 := fun zero => minors 1 (just i) (just j) ((det_fin_one _).trans zero)
  simpa [zero, entry, Pi.single_apply, apply_ite read] using multiplies (Pi.single j v) i

theorem IsMDS.entriesInvertible_symm (mds : IsMDS L) : EntriesInvertible L.symm := by
  obtain ⟨F, _, read, A, minors, multiplies⟩ := mds
  refine entriesInvertible_of_kernel fun i j v zero => ?_
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by have := i.2; omega⟩
  have image : L (L.symm (Pi.single j v)) = Pi.single j v := L.apply_symm_apply _
  generalize L.symm (Pi.single j v) = x at zero image
  -- The other words of `x` are in the kernel of the matrix without row `j` and column `i`.
  have others : (fun l => read (x (i.succAbove l))) = 0 :=
    eq_zero_of_mulVec_eq_zero (minors n j.succAboveEmb i.succAboveEmb) <| funext fun l => by
      simpa [image, zero, Fin.sum_univ_succAbove _ i, mulVec, dotProduct] using (multiplies x (j.succAbove l)).symm
  obtain rfl : x = 0 := funext ((Fin.forall_iff_succAbove i).2 ⟨zero, fun l => by simpa using congrFun others l⟩)
  simpa using (congrFun image j).symm

theorem admissible_of_isMDS {Λ : Mixing K w} (mds : ∀ round k, IsMDS (Λ round k)) : Admissible Λ :=
  fun round k => ⟨(mds round k).entriesInvertible, (mds round k).entriesInvertible_symm⟩

end SecretSBoxes.Cipher
