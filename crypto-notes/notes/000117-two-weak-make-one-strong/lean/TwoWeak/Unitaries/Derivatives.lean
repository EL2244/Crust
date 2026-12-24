import TwoWeak.Definitions.Groups
import Shared.Quantum.Definitions.States

/-!
# Differentiating polynomials on the unitary group

A polynomial in the entries of `U` and their conjugates is differentiated by the product rule, with no limits. Its derivative in
the direction `X` is the rate at which it changes when `U` moves towards `U (1 + X)`. That motion stays in the group if `X` is
skew-Hermitian, and the derivative is extended to all matrices `X` by complex linearity.
-/

noncomputable section
namespace TwoWeak.Poincare
open Matrix Shared.Quantum
variable {ι α : Type} [Fintype ι] [DecidableEq ι]

theorem linear_eq_sum (ℓ : Op ι →ₗ[ℂ] ℂ) (X : Op ι) : ℓ X = ∑ a, ∑ b, X a b * ℓ (single a b 1) := by
  simp only [← smul_eq_mul, ← map_smul, ← map_sum, smul_single]
  simp only [smul_eq_mul, mul_one, ← matrix_eq_sum_single]

/-- `f` is a polynomial, and `f' X` is its derivative in the direction `X`. -/
inductive HasDerivative : (unitaryGroup ι ℂ → ℂ) → (Op ι → unitaryGroup ι ℂ → ℂ) → Prop
  | const (c : ℂ) : HasDerivative (fun _ => c) fun _ _ => 0
  | linear (ℓ : Op ι →ₗ[ℂ] ℂ) : HasDerivative (fun U => ℓ U.1) fun X U => ℓ (U.1 * X)
  | conj {f f'} : HasDerivative f f' → HasDerivative (fun U => star (f U)) fun X U => -star (f' Xᴴ U)
  | add {f f' g g'} : HasDerivative f f' → HasDerivative g g' → HasDerivative (fun U => f U + g U) fun X U => f' X U + g' X U
  | mul {f f' g g'} : HasDerivative f f' → HasDerivative g g' →
    HasDerivative (fun U => f U * g U) fun X U => f' X U * g U + f U * g' X U

namespace HasDerivative
variable {f g : unitaryGroup ι ℂ → ℂ} {f' g' : Op ι → unitaryGroup ι ℂ → ℂ}

protected theorem congr (h : HasDerivative f f') (same : ∀ U, f U = g U) (same' : ∀ X U, f' X U = g' X U) : HasDerivative g g' :=
  funext same ▸ funext₂ same' ▸ h

protected theorem sum (s : Finset α) {f : α → unitaryGroup ι ℂ → ℂ} {f' : α → Op ι → unitaryGroup ι ℂ → ℂ}
    (h : ∀ j ∈ s, HasDerivative (f j) (f' j)) : HasDerivative (fun U => ∑ j ∈ s, f j U) fun X U => ∑ j ∈ s, f' j X U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact const 0
  | insert j s new ih =>
    simpa only [Finset.sum_insert new] using (h j (s.mem_insert_self j)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem linear_mul (ℓ : Op ι →ₗ[ℂ] ℂ) (Y : Op ι) : HasDerivative (fun U => ℓ (U.1 * Y)) fun X U => ℓ (U.1 * X * Y) :=
  linear (ℓ ∘ₗ .mulRight ℂ Y)

protected theorem continuous (h : HasDerivative f f') : Continuous f := by
  induction h with
  | const c => exact continuous_const
  | linear ℓ => exact ℓ.continuous_of_finiteDimensional.comp continuous_subtype_val
  | conj _ ih => exact ih.star
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ _ ih ih' => exact ih.mul ih'

protected theorem map_add (h : HasDerivative f f') (X Y : Op ι) (U) : f' (X + Y) U = f' X U + f' Y U := by
  induction h generalizing X Y with
  | const c => simp
  | linear ℓ => simp [Matrix.mul_add]
  | conj _ ih => simp only [conjTranspose_add, ih, star_add, neg_add]
  | add _ _ ih ih' => simp only [ih, ih']; ring
  | mul _ _ ih ih' => simp only [ih, ih']; ring

protected theorem map_smul (h : HasDerivative f f') (c : ℂ) (X : Op ι) (U) : f' (c • X) U = c * f' X U := by
  induction h generalizing c X with
  | const c => simp
  | linear ℓ => simp
  | conj _ ih => simp [ih]
  | add _ _ ih ih' => simp only [ih, ih']; ring
  | mul _ _ ih ih' => simp only [ih, ih']; ring

theorem eq_sum (h : HasDerivative f f') (X : Op ι) (U) : f' X U = ∑ a, ∑ b, X a b * f' (single a b 1) U :=
  linear_eq_sum ⟨⟨(f' · U), (h.map_add · · U)⟩, (h.map_smul · · U)⟩ X

/-- Translating a polynomial conjugates the directions. -/
theorem translate (h : HasDerivative f f') (V : unitaryGroup ι ℂ) :
    HasDerivative (fun U => f (U * V)) fun X U => f' (V.1ᴴ * X * V.1) (U * V) := by
  induction h with
  | const c => exact const c
  | linear ℓ =>
    refine (linear_mul ℓ V.1).congr (fun _ => rfl) fun X U => congrArg ℓ ?_
    calc U.1 * X * V.1 = U.1 * (V.1 * V.1ᴴ) * X * V.1 := by rw [show V.1 * V.1ᴴ = 1 from V.2.2, Matrix.mul_one]
      _ = U.1 * V.1 * (V.1ᴴ * X * V.1) := by simp only [Matrix.mul_assoc]
  | conj _ ih => exact ih.conj.congr (fun _ => rfl) fun X U => by simp [Matrix.mul_assoc]
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ _ ih ih' => exact ih.mul ih'

/-- Derivatives are polynomials, and the commutator of two derivatives is the derivative along the commutator. -/
theorem exists_second (h : HasDerivative f f') : ∃ f'' : Op ι → Op ι → unitaryGroup ι ℂ → ℂ,
    (∀ X, HasDerivative (f' X) (f'' X)) ∧ ∀ X Y U, f' (X * Y - Y * X) U = f'' Y X U - f'' X Y U := by
  induction h with
  | const c => exact ⟨_, fun _ => const 0, by simp⟩
  | linear ℓ => exact ⟨_, linear_mul ℓ, by simp [Matrix.mul_sub, Matrix.mul_assoc]⟩
  | conj _ ih =>
    obtain ⟨f'', second, bracket⟩ := ih
    exact ⟨fun X Y U => star (f'' Xᴴ Yᴴ U), fun X => ((const (-1)).mul (second Xᴴ).conj).congr (by simp) (by simp),
      by simp [bracket]⟩
  | add _ _ ih ih' =>
    obtain ⟨⟨f'', hf, bracket⟩, g'', hg, bracket'⟩ := And.intro ih ih'
    exact ⟨_, fun X => (hf X).add (hg X), fun X Y U => by simp only [bracket, bracket']; ring⟩
  | mul h h' ih ih' =>
    obtain ⟨⟨f'', hf, bracket⟩, g'', hg, bracket'⟩ := And.intro ih ih'
    exact ⟨_, fun X => ((hf X).mul h').add (h.mul (hg X)), fun X Y U => by simp only [bracket, bracket']; ring⟩

end HasDerivative

/-- `f` is a polynomial whose gradient has length at most `L` everywhere, for the Hilbert–Schmidt norm. -/
def HasSlope (L : ℝ) (f : unitaryGroup ι ℂ → ℂ) : Prop := ∃ f', HasDerivative f f' ∧ ∀ X U, ‖f' X U‖ ≤ L * X.frobeniusNorm

end TwoWeak.Poincare
