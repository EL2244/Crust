import AESIndependence.Definitions.AESLike

/-! # The blocks of an MDS matrix, and those of its inverse, are invertible -/

namespace AESIndependence

variable {W : Type} [AddCommGroup W] {a : ℕ} {M : (Fin a → W) ≃+ (Fin a → W)}

theorem IsMDS.injective_block (h : IsMDS M) (i j : Fin a) : Function.Injective fun w => M (Pi.single j w) i := by
  intro w w' (same : M _ i = M _ i)
  have := h {i} {j} rfl (Pi.single j w - Pi.single j w') (fun k hk => by simp_all) (by simp [same])
  simpa [sub_eq_zero] using congrFun this j

/-- A block of the inverse belongs to the submatrix that leaves out one row and one column. -/
theorem IsMDS.injective_inverse_block (h : IsMDS M) (i j : Fin a) :
    Function.Injective fun w => M.symm (Pi.single j w) i := by
  intro w w' (same : M.symm _ i = M.symm _ i)
  have := h {j}ᶜ {i}ᶜ (by simp [Finset.card_compl]) (M.symm (Pi.single j w) - M.symm (Pi.single j w')) (by simp [same])
    fun k hk => by simp_all
  simpa using congrFun (M.symm.injective (sub_eq_zero.1 this)) j

theorem IsMDS.invertibleBlocks [Finite W] (h : IsMDS M) (ha : 0 < a) : InvertibleBlocks M :=
  ⟨⟨0, ha⟩, fun _ => ⟨Finite.injective_iff_bijective.1 (h.injective_block _ _),
    Finite.injective_iff_bijective.1 (h.injective_inverse_block _ _)⟩⟩

end AESIndependence
