import Froberg.TwoConstructions.ModuleToMap.MatricesOnLine
import Froberg.Dual.Semicontinuity
/-!
# Rescaling t

The substitution t ↦ ut multiplies the coefficients of a solution φ, and those of the matrices, by powers of u. This
file follows the linear system for Φ_c through such changes.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M : Type u} [AddCommGroup M] [Module F M]

/-- Multiply the coefficient with index `a` by `w a`. -/
def reweight (w : ℕ → F) : End F (ℕ → M) := .pi fun a => w a • .proj a

theorem reweight_apply (w : ℕ → F) (φ : ℕ → M) (a : ℕ) : reweight w φ a = w a • φ a := rfl

/-- The matrix ∑_b ω_b t^b Y_b. -/
def weighted {g : ℕ} (Y : Fin (g + 1) → End F M) (ω : Fin (g + 1) → F) : End F (ℕ → M) :=
  polyMap fun b => ω b • Y b

theorem weighted_apply {g : ℕ} (Y : Fin (g + 1) → End F M) (ω : Fin (g + 1) → F) (φ : ℕ → M) (a : ℕ) :
    weighted Y ω φ a = ∑ b, ω b • Y b (φ (a + b.1)) := rfl

theorem solutionDim_eq {Λ : Type} {g : ℕ} (T : Submodule F M) (Y : Λ → Fin (g + 1) → End F M)
    (o c : ℕ) (S : Finset Λ) (d : Λ → ℕ) (ω : Λ → Fin (g + 1) → F) : solutionDim T Y o c S d ω =
    dim (moduloPowers (supportedOn (Finset.Ico o (o + c)) T) S (fun l => weighted (Y l) (ω l)) d) := rfl

/-- If the reweighting `w` turns one matrix into a multiple of another, it turns solutions into solutions. -/
theorem weighted_pow_reweight {g : ℕ} (Y : Fin (g + 1) → End F M) {ω ω' : Fin (g + 1) → F} (w : ℕ → F) (κ : F)
    (h : ∀ a b, ω' b * w (a + b.1) = κ * (w a * ω b)) (d : ℕ) (φ : ℕ → M)
    (hφ : (weighted Y ω ^ d) φ = 0) : (weighted Y ω' ^ d) (reweight w φ) = 0 := by
  induction d generalizing φ with
  | zero =>
    rw [pow_zero, End.one_apply] at hφ ⊢
    rw [hφ, map_zero]
  | succ d ih =>
    have e : weighted Y ω' (reweight w φ) = κ • reweight w (weighted Y ω φ) := funext fun a => by
      simp only [Pi.smul_apply, weighted_apply, reweight_apply, map_smul, Finset.smul_sum, smul_smul, h]
    rw [pow_succ, End.mul_apply] at hφ ⊢
    rw [e, map_smul, ih _ hφ, smul_zero]

/-- A solution remains one when each matrix is multiplied by a scalar. -/
theorem solutionDim_le_of_smul {Λ : Type} {g : ℕ} (T : Submodule F M) [FiniteDimensional F T]
    (Y : Λ → Fin (g + 1) → End F M) (o c : ℕ) (S : Finset Λ) (d : Λ → ℕ) {ω ω' : Λ → Fin (g + 1) → F}
    (h : ∀ l, ∃ κ : F, ∀ b, ω' l b = κ * ω l b) :
    solutionDim T Y o c S d ω ≤ solutionDim T Y o c S d ω' := by
  rw [solutionDim_eq, solutionDim_eq]
  refine dim_mono fun φ hφ => ?_
  obtain ⟨supported, solves⟩ := mem_moduloPowers.1 hφ
  refine mem_moduloPowers.2 ⟨supported, fun l hl => ?_⟩
  obtain ⟨κ, hκ⟩ := h l
  have scaled := weighted_pow_reweight (Y l) (ω := ω l) (ω' := ω' l) (fun _ => 1) κ
    (fun a b => by rw [mul_one, one_mul, hκ]) (d l) φ (solves l hl)
  have e : reweight (fun _ => (1 : F)) φ = φ := funext fun a => one_smul F (φ a)
  rwa [e] at scaled

/-- If all weights are powers of `s`, then the system depends polynomially on `s`. -/
theorem isPolynomial_weighted_pow {g : ℕ} (Y : Fin (g + 1) → End F M) (ω : Fin (g + 1) → F) (e : Fin (g + 1) → ℕ)
    (w : ℕ → ℕ) (d : ℕ) {J : Finset ℕ} {φ : ℕ → M} (hφ : ∀ a, a ∉ J → φ a = 0) :
    IsPolynomial fun s : F => (weighted Y (fun b => s ^ e b * ω b) ^ d) (reweight (fun a => s ^ w a) φ) := by
  have matrix : IsPolynomial fun s : F => weighted Y fun b => s ^ e b * ω b :=
    IsPolynomial.shiftSum (Y := fun s b => (s ^ e b * ω b) • Y b) _ fun b =>
      ((IsPolynomial.const (ω b • Y b)).pow_smul (e b)).congr fun s => smul_smul _ _ _
  have vector : IsPolynomial fun s : F => ∑ a ∈ J, s ^ w a • (Pi.single a (φ a) : ℕ → M) :=
    IsPolynomial.sum J fun a _ => (IsPolynomial.const _).pow_smul (w a)
  refine (matrix.pow d).app (vector.congr fun s => funext fun a => ?_)
  simp +contextual [reweight_apply, Pi.single_apply, hφ a]

end Froberg.Dual
