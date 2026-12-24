import TensorIsomorphism.Time.FairCoins
import TensorIsomorphism.Time.Reductions

/-! # An efficient family of ladders with negligible `ζ` and `δ` produces a key -/

noncomputable section
namespace TensorIsomorphism.Ladder
open Complexity Cryptography Filter

/-- A sequence of ladders is efficient, and eventually valid with negligible `ζ` and `δ`. -/
structure IsPolynomial (𝓛 : ℕ → Ladder) : Prop where
  efficient : IsEfficient 𝓛
  valid : ∃ (ζ δ : ℕ → ℝ) (sampler : ℕ → ℕ), Negligible ζ ∧ Negligible δ ∧ PBound enc sampler ∧
    ∀ᶠ n in atTop, (𝓛 n).Valid (ζ n) (δ n) (sampler n)

/-- Masks hide at all the levels `1, …, L`. -/
def Hides (𝒜 : Adversaries) (𝓛 : Ladder) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ j ∈ Set.Icc 1 𝓛.L, MasksHide 𝒜 (𝓛.μ j) (𝓛.mask j) S ε

variable {𝓛 : ℕ → Ladder} {𝒜 : Adversaries}

theorem monotonic_hides : Monotonic fun n => Hides 𝒜 (𝓛 n) := fun _ _ _ _ _ h hS hε j hj => (h j hj).mono hS hε

namespace IsPolynomial
variable (h : IsPolynomial 𝓛)
include h

/-- With `λ = n`, the walk is secure if masks hide at all its levels. -/
theorem secure (hide : Polynomially fun n => Hides 𝒜 (𝓛 n)) : Polynomially fun n => Secure 𝒜 ((𝓛 n).walk n) := by
  obtain ⟨ζ, δ, sampler, hζ, hδ, small, valid⟩ := h.valid
  obtain ⟨W, hW, secure⟩ := h.efficient.secure small
  have computed := h.efficient.computed
  refine polynomially_of_loss hide monotonic_hides monotonic_cannotTell
    (hW.pull (fun n => (n, n)) (PTime.self.pair .self))
    (loss := fun n => 16 * n * (𝓛 n).L * (3 * ((𝓛 n).L + (𝓛 n).D) + 1)) (by polytime) (hζ.add hδ) ?_
  filter_upwards [valid] with n valid S ε nonneg hide
  obtain ⟨ζ0, δ0⟩ := valid.nonneg
  refine (secure n n valid le_rfl hide).2.mono le_rfl
    ((advantageBound_le le_rfl (Nat.le_add_left _ (𝓛 n).L) (Nat.le_add_right ..) n nonneg ζ0 δ0).trans ?_)
  generalize (𝓛 n).L + (𝓛 n).D = d
  push_cast
  rw [mul_assoc _ (3 * (d : ℝ) + 1)]
  exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg d.cast_nonneg ζ0, mul_nonneg d.cast_nonneg δ0])
    (by positivity)

/-- Conversely, they hide at all its levels if it is secure. -/
theorem hides (secure : Polynomially fun n => Secure 𝒜 ((𝓛 n).walk n)) : Polynomially fun n => Hides 𝒜 (𝓛 n) := by
  obtain ⟨ζ, δ, sampler, hζ, hδ, -, valid⟩ := h.valid
  obtain ⟨W, hW, hide⟩ := h.efficient.masksHide
  have computed := h.efficient.computed
  refine polynomially_of_loss secure monotonic_cannotTell monotonic_hides
    (hW.pull (fun n => (n, n)) (PTime.self.pair .self)) (loss := fun n => 2 * (𝓛 n).Λ + 2) (by polytime) (hζ.add hδ) ?_
  filter_upwards [valid, eventually_ge_atTop 1] with n valid pos S ε nonneg secure j hj
  obtain ⟨ζ0, δ0⟩ := valid.nonneg
  refine (hide n n valid pos le_rfl secure j hj).mono le_rfl ?_
  push_cast
  linarith [mul_nonneg (𝓛 n).Λ.cast_nonneg ζ0, mul_nonneg (𝓛 n).Λ.cast_nonneg δ0]

theorem keyAgreement (hide : Polynomially fun n => Hides 𝒜 (𝓛 n)) : KeyAgreement 𝒜 fun n => 2 * (𝓛 n).L + 1 := by
  obtain ⟨_, _, _, -, -, -, valid⟩ := h.valid
  have diagonal : PTime enc fun n : ℕ => (n, n) := PTime.self.pair .self
  refine (RunsInPolyTime.comp h.efficient.runsInPolyTime _ diagonal).keyAgreement
    (h.efficient.written_message.comp _ diagonal)
    (Level.of_le_exp one_pos (valid.mono fun n valid => ?_)) (h.secure hide)
  simpa only [Real.rpow_one] using valid.error_le n

end IsPolynomial
end TensorIsomorphism.Ladder
