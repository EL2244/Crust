import Shared.Probability.Fourier.Binary
import Shared.Probability.Uniform

/-!
# Linear functionals on Boolean functions

A linear functional `W` on the Boolean functions of a point is the sum over some set of points. Unless it vanishes on a
space of functions, its value on a uniform element of that space is a fair coin.
-/

noncomputable section
namespace OptimalRounds.LowMC

/-- A linear functional on the Boolean functions on `Ω`. -/
abbrev Functional (Ω : Type) := Module.Dual (ZMod 2) (Ω → ZMod 2)

/-- A vector space of Boolean functions on `Ω`. -/
abbrev Space (Ω : Type) := Submodule (ZMod 2) (Ω → ZMod 2)

variable {Ω : Type} {C : Space Ω} {W : Functional Ω}

/-- `W` vanishes on all of `C`. -/
def Annihilates (W : Functional Ω) (C : Space Ω) : Prop := C ≤ LinearMap.ker W

theorem Annihilates.eq_zero (h : Annihilates W C) {φ : Ω → ZMod 2} (hφ : φ ∈ C) : W φ = 0 := h hφ

theorem not_annihilates_iff : ¬Annihilates W C ↔ ∃ φ ∈ C, W φ = 1 := by
  have bit : ∀ a : ZMod 2, ¬a = 0 ↔ a = 1 := by decide
  simp only [Annihilates, SetLike.not_le_iff_exists, LinearMap.mem_ker, bit]

/-- The functional `φ ↦ W (a φ)`. -/
def weighted (W : Functional Ω) (a : Ω → ZMod 2) : Functional Ω := W ∘ₗ LinearMap.mulLeft (ZMod 2) a

@[simp] theorem weighted_apply (a φ : Ω → ZMod 2) : weighted W a φ = W (a * φ) := rfl

/-- The Schur square `C²`: the span of the products of two elements of `C`. -/
abbrev square (C : Space Ω) : Space Ω := C * C

theorem le_square (one : 1 ∈ C) : C ≤ square C := le_mul_of_one_le_right' (Submodule.one_le.2 one)

theorem annihilates_square_iff : Annihilates W (square C) ↔ ∀ a ∈ C, Annihilates (weighted W a) C := Submodule.mul_le

theorem exists_of_not_annihilates_square (h : ¬Annihilates W (square C)) : ∃ a ∈ C, ∃ b ∈ C, W (a * b) = 1 := by
  simpa only [annihilates_square_iff, not_forall, not_annihilates_iff, exists_prop, weighted_apply] using h

variable [Finite Ω]

theorem law_apply (h : ¬Annihilates W C) : (law fun φ : C => W φ) = unif (ZMod 2) := by
  obtain ⟨φ, mem, one⟩ := not_annihilates_iff.1 h
  exact law_of_surjective (W ∘ₗ C.subtype).toAddMonoidHom fun c => ⟨c • ⟨φ, mem⟩, by simp [one]⟩

theorem pr_apply_eq (h : ¬Annihilates W C) (c : ZMod 2) : ((unif C).pr fun φ => W φ = c) = 1 / 2 := by
  simpa using pr_eq_of_unif (law_apply h) c

open Classical in
theorem ex_bitSign_apply (W : Functional Ω) (C : Space Ω) :
    ((unif C).ex fun φ => bitSign (W φ)) = if Annihilates W C then 1 else 0 := by
  split_ifs with h
  · simp [show ∀ φ : C, W φ = 0 from fun φ => h.eq_zero φ.2]
  · rw [ex_unif_comp (law_apply h) bitSign, ex_unif_bitSign]

end OptimalRounds.LowMC
