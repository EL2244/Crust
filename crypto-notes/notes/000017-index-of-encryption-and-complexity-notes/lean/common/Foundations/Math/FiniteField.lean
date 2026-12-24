import Foundations.Math.F2

/-! Proves that every field of characteristic 2 has an additive map to the bits sending 1 to 1, and that for
nonzero n some finite field has additive group isomorphic to n-bit strings. -/

noncomputable section

namespace Pke

/-- There is an additive map to the bits sending `1` to `1`. -/
theorem exists_addMonoidHom_map_one (K : Type) [Field K] [CharP K 2] : ∃ ψ : K →+ F2, ψ 1 = 1 := by
  let := ZMod.algebra K 2
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one F2 (one_ne_zero' K)
  exact ⟨ψ.toAddMonoidHom, hψ⟩

/-- There is a field with additive group isomorphic to the group of `n`-bit strings. -/
theorem exists_field_addEquiv {n : ℕ} (hn : n ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Nonempty (K ≃+ (Fin n → F2)) :=
  ⟨GaloisField 2 n, inferInstance, .ofFinite _,
    ⟨(Module.finBasisOfFinrankEq F2 _ (GaloisField.finrank 2 hn)).equivFun.toAddEquiv⟩⟩

end Pke
