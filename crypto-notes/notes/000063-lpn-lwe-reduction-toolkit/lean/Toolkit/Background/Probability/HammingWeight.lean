import Mathlib
import Shared.Algebra.Hamming
/-! Two facts about the Hamming weight. -/
namespace Toolkit
variable {R m ι κ : Type} [Fintype m] [Fintype ι] [Fintype κ] [Zero R] [DecidableEq R]

theorem hammingNorm_elim (e : ι → R) (v : κ → R) : hammingNorm (Sum.elim e v) = hammingNorm e + hammingNorm v := by
  simp only [hammingNorm_eq_sum, Fintype.sum_sum_type]; rfl

/-- Two vectors of the same weight have their zeros at the same places, up to a permutation. -/
theorem exists_perm_of_hammingNorm_eq {x y : m → R} (same : hammingNorm y = hammingNorm x) :
    ∃ π : m ≃ m, ∀ i, x (π i) = 0 ↔ y i = 0 := by
  have nonzeros : {i // y i ≠ 0} ≃ {i // x i ≠ 0} :=
    Fintype.equivOfCardEq (by rwa [Fintype.card_subtype, Fintype.card_subtype])
  refine ⟨nonzeros.extendSubtype, fun i => ⟨fun zero => ?_, fun zero => ?_⟩⟩
  · exact by_contra fun h => nonzeros.extendSubtype_mem i h zero
  · exact not_not.1 (nonzeros.extendSubtype_not_mem i (not_not.2 zero))

end Toolkit
