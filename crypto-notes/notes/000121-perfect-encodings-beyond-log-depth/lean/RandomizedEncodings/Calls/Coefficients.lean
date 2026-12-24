import RandomizedEncodings.Calls.Depth

/-! # Recovering the argument of a call from its values

A space of functions of dimension `n` is determined by its values at `n` points. -/

noncomputable section

namespace RandomizedEncodings

open Complexity

/-- If a function is linear in at most `2 ^ k` coefficients, such as those of a polynomial, then an encoder that reads
its values can find coefficients for it in depth `k`. -/
theorem exists_coefficients {X M : Type} [Finite M] {k : ℕ} (L : (M → F2) →ₗ[F2] X → F2) (hM : Nat.card M ≤ 2 ^ k) :
    ∃ R : (X → F2) →ₗ[F2] M → F2, HasMapDepth R k ∧ ∀ c, L (R (L c)) = L c := by
  have := Fintype.ofFinite M
  -- The value at a point is a linear form in the coefficients. Take a basis among these forms.
  obtain ⟨κ, point, -, spans, independent⟩ := exists_linearIndependent' F2 fun x => LinearMap.proj x ∘ₗ L
  have := @Fintype.ofFinite κ independent.finite
  have few : Nat.card κ ≤ Nat.card M := by simpa using independent.fintype_card_le_finrank
  let values := LinearMap.funLeft F2 F2 point ∘ₗ L
  obtain ⟨g, hg⟩ := values.rangeRestrict.exists_rightInverse_of_surjective values.range_rangeRestrict
  obtain ⟨R, rfl⟩ := g.exists_extend
  refine ⟨R ∘ₗ LinearMap.funLeft F2 F2 point, fun j => ?_, fun c => funext fun x => ?_⟩
  · exact ((HasMapDepth.of_linear R (few.trans hM)).apply (e := 0) (fun i => .coord (point i)) j).mono (by omega)
  · have same : values (R (values c)) = values c := congr(($hg (values.rangeRestrict c)).val)
    exact LinearMap.eqOn_span (f := Module.Dual.eval F2 _ (R (values c))) (g := Module.Dual.eval F2 _ c)
      (Set.forall_mem_range.2 (congrFun same)) (spans.ge (Submodule.subset_span ⟨x, rfl⟩))

end RandomizedEncodings
