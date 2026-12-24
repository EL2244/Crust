import Shared.Quantum.Mixed.Density
import Shared.Probability.Basic

/-!
# Tests

The paper compares states by their trace distance. We use the dual form: two states are close if no test tells them
apart.
-/

noncomputable section
namespace OneQuantumParty
open Matrix Shared.Quantum
variable {Q Q' α : Type} [Fintype Q] [Fintype Q'] {f : Ket Q → ℝ}

/-- A test is the mean of a measurement with outcomes in [-1, 1], as a function of an unnormalized vector. -/
structure IsTest (f : Ket Q → ℝ) : Prop where
  observable : ∃ M : Op Q, ∀ ψ, f ψ = expectation M (ketbra ψ ψ)
  bounded : ∀ ψ, |f ψ| ≤ normSq ψ

namespace IsTest

theorem le_normSq (h : IsTest f) (ψ : Ket Q) : f ψ ≤ normSq ψ := (abs_le.1 (h.bounded ψ)).2

theorem neg_normSq_le (h : IsTest f) (ψ : Ket Q) : -normSq ψ ≤ f ψ := (abs_le.1 (h.bounded ψ)).1

theorem map_smul (h : IsTest f) (c : ℝ) (ψ : Ket Q) : f ((c : ℂ) • ψ) = c ^ 2 * f ψ := by
  obtain ⟨M, hM⟩ := h.observable
  simp [-Complex.coe_smul, hM, expectation_ketbra, mulVec_smul, braket_smul_left, braket_smul_right]
  ring

/-- Close vectors pass a test almost equally well. This is inequality (7.2). Here and below a square root √d is replaced
by its linear upper bound γ + d / γ, up to constants, so that errors can simply be averaged. -/
theorem le_add (h : IsTest f) {γ : ℝ} (hγ : 0 < γ) (φ ψ : Ket Q) :
    f φ ≤ f ψ + γ * (normSq φ + normSq ψ) + normSq (φ - ψ) / (2 * γ) := by
  obtain ⟨M, hM⟩ := h.observable
  have polarize : f ((γ : ℂ) • (φ + ψ) + (φ - ψ)) - f ((γ : ℂ) • (φ + ψ) - (φ - ψ)) = 4 * γ * (f φ - f ψ) := by
    simp [-Complex.coe_smul, hM, expectation_ketbra, mulVec_add, mulVec_sub, mulVec_smul, braket_smul_left,
      braket_smul_right, braket_add_left, braket_add_right, braket_sub_left, braket_sub_right]
    ring
  have short : normSq ((γ : ℂ) • (φ + ψ)) ≤ γ ^ 2 * (2 * (normSq φ + normSq ψ)) := by
    rw [normSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    gcongr
    linarith [normSq_add φ ψ, normSq_sub φ ψ, normSq_nonneg (φ - ψ)]
  generalize (γ : ℂ) • (φ + ψ) = s at polarize short
  generalize φ - ψ = d at polarize ⊢
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith [h.le_normSq (s + d), h.neg_normSq_le (s - d), normSq_add s d, normSq_sub s d]

/-- A test may be chosen at random. -/
theorem ex (μ : Law α) {f : α → Ket Q → ℝ} (h : ∀ a, IsTest (f a)) : IsTest fun ψ => μ.ex fun a => f a ψ where
  observable := by
    choose M hM using fun a => (h a).observable
    exact ⟨∑ a ∈ μ.support, μ.mass a • M a, fun ψ => by
      simp only [Law.ex_eq_sum_support, expectation_sum_left, expectation_smul_left, hM]⟩
  bounded ψ := μ.abs_ex_le_const fun a => (h a).bounded ψ

/-- A test may be chosen by a measurement with the operators `L a`. -/
theorem measure [Fintype α] {f : α → Ket Q' → ℝ} (h : ∀ a, IsTest (f a)) {L : α → Matrix Q' Q ℂ}
    (total : ∀ ψ, ∑ a, normSq (L a *ᵥ ψ) = normSq ψ) : IsTest fun ψ => ∑ a, f a (L a *ᵥ ψ) where
  observable := by
    choose M hM using fun a => (h a).observable
    exact ⟨∑ a, (L a)ᴴ * M a * L a, fun ψ => by simp only [expectation_sum_left, ← expectation_conj, conj_ketbra, hM]⟩
  bounded ψ := (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => (h a).bounded _).trans (total ψ).le)

theorem comp {L : Matrix Q Q' ℂ} (h : IsTest f) (total : ∀ ψ, normSq (L *ᵥ ψ) = normSq ψ) :
    IsTest fun ψ => f (L *ᵥ ψ) := by
  simpa using measure (α := Unit) (fun _ => h) (L := fun _ => L) (by simpa using total)

end IsTest
end OneQuantumParty
