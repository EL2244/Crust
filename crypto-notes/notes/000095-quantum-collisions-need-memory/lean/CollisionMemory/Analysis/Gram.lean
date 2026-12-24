import CollisionMemory.Analysis.Exponential
import Shared.LinearAlgebra.Estimates

/-!
# Gram kernels

The vectors of the paper live in a Fock space of infinite dimension. We only ever need their inner products, which are
given by explicit formulas. A formula `K p q` is the inner product of some vectors indexed by `p` and `q` exactly if it is
a positive semidefinite kernel. The existence of exponential vectors becomes the fact that `exp K` is again such a kernel.
-/

noncomputable section
namespace CollisionMemory
open Finset Filter ComplexConjugate
open scoped ComplexOrder InnerProductSpace
variable {α β κ : Type} {K K' : α → α → ℂ}

/-- `K p q` is the inner product of vectors indexed by `p` and `q`. There may be infinitely many indices. -/
def IsGram (K : α → α → ℂ) : Prop := (Matrix.of K).PosSemidef

theorem isGram_inner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : α → H) :
    IsGram fun p q => ⟪v p, v q⟫_ℂ := by
  refine ⟨Matrix.isHermitian_gram ℂ v, fun x => ?_⟩
  simpa [Finsupp.sum, ← sum_coe_sort x.support, dotProduct, Matrix.mulVec, mul_sum, mul_assoc] using
    (Matrix.posSemidef_gram ℂ fun p : x.support => v p).dotProduct_mulVec_nonneg fun p => x p

namespace IsGram

theorem congr (h : IsGram K) (eq : ∀ p q, K p q = K' p q) : IsGram K' := funext₂ eq ▸ h

theorem nonneg (h : IsGram K) (p : α) : 0 ≤ K p p := Matrix.PosSemidef.diag_nonneg h

theorem conj_eq (h : IsGram K) (p q : α) : conj (K p q) = K q p := h.1.apply q p

/-- Moore's theorem: a Gram kernel does come from vectors in a Hilbert space. -/
theorem exists_vectors (h : IsGram K) : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (v : α → H), ∀ p q, K p q = ⟪v p, v q⟫_ℂ := by
  let k : Matrix α α (ℂ →L[ℂ] ℂ) := .of fun p q => K p q • 1
  have : Fact k.PosSemidef := by
    refine ⟨(RKHS.posSemidef_tfae.out 3 1).1 (show k.IsHermitian ∧ _ from ⟨Matrix.ext fun p q => ?_, fun x => ?_⟩)⟩
    · simp [k, h.conj_eq]
    · refine (Complex.nonneg_iff.1 (h.2 x)).1.trans_eq (congrArg Complex.re ?_)
      refine Finsupp.sum_congr fun p _ => Finsupp.sum_congr fun q _ => ?_
      simp [k, h.conj_eq]
      ring
  refine ⟨RKHS.OfKernel k, inferInstance, inferInstance, inferInstance, fun p => RKHS.kerFun (RKHS.OfKernel k) p 1,
    fun p q => ?_⟩
  rw [← RKHS.kernel_inner, RKHS.OfKernel.kernel_ofKernel]
  simp [k, h.conj_eq]

theorem cauchy_schwarz (h : IsGram K) (p q : α) : ‖K p q‖ ≤ √(K p p).re * √(K q q).re := by
  obtain ⟨H, _, _, -, v, eq⟩ := h.exists_vectors
  simpa only [eq, norm_eq_sqrt_re_inner (𝕜 := ℂ) (v _), RCLike.re_to_complex] using norm_inner_le_norm (𝕜 := ℂ) (v p) (v q)

theorem comp (h : IsGram K) (φ : β → α) : IsGram fun p q => K (φ p) (φ q) := Matrix.PosSemidef.submatrix h φ

theorem rankOne (c : α → ℂ) : IsGram fun p q => conj (c p) * c q := (isGram_inner c).congr fun _ _ => mul_comm _ _

theorem add (h : IsGram K) (h' : IsGram K') : IsGram fun p q => K p q + K' p q := Matrix.PosSemidef.add h h'

theorem smul (h : IsGram K) {r : ℝ} (hr : 0 ≤ r) : IsGram fun p q => r * K p q :=
  Matrix.PosSemidef.smul h (Complex.zero_le_real.2 hr)

theorem sum (s : Finset κ) {K : κ → α → α → ℂ} (h : ∀ k ∈ s, IsGram (K k)) : IsGram fun p q => ∑ k ∈ s, K k p q :=
  congr (K := Matrix.of.symm (∑ k ∈ s, .of (K k))) (Matrix.posSemidef_sum s h) fun p q => Matrix.sum_apply p q s _

/-- Schur's product theorem: these are the inner products of tensor products. -/
theorem mul (h : IsGram K) (h' : IsGram K') : IsGram fun p q => K p q * K' p q := Matrix.PosSemidef.hadamard h h'

theorem pow (h : IsGram K) : ∀ n : ℕ, IsGram fun p q => K p q ^ n
  | 0 => (rankOne fun _ => 1).congr (by simp)
  | n + 1 => (h.pow n).mul h

/-- The inner products of linear combinations. -/
theorem combination [Fintype κ] (h : IsGram K) (c : β → κ → ℂ) (φ : β → κ → α) :
    IsGram fun p q => ∑ k, ∑ l, conj (c p k) * c q l * K (φ p k) (φ q l) := by
  obtain ⟨H, _, _, -, v, eq⟩ := h.exists_vectors
  refine (isGram_inner fun p => ∑ k, c p k • v (φ p k)).congr fun p q => ?_
  simp only [sum_inner, inner_smul_left]
  simp only [inner_sum, inner_smul_right, mul_sum, eq, mul_assoc]

/-- A linear combination has a nonnegative squared length. -/
theorem combination_nonneg [Fintype κ] (h : IsGram K) (p : κ → α) (c : κ → ℂ) :
    0 ≤ ∑ i, ∑ j, conj (c i) * c j * K (p i) (p j) :=
  (h.combination (fun _ : Unit => c) fun _ => p).nonneg ()

theorem of_tendsto {K : ℕ → α → α → ℂ} (h : ∀ n, IsGram (K n))
    (lim : ∀ p q, Tendsto (fun n => K n p q) atTop (nhds (K' p q))) : IsGram K' :=
  ⟨Matrix.ext fun p q => tendsto_nhds_unique ((lim q p).star.congr fun n => (h n).conj_eq q p) (lim p q), fun x =>
    ge_of_tendsto' (tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => ((lim p q).const_mul _).mul_const _)
      fun n => (h n).2 x⟩

/-- The inner products of exponential vectors. -/
theorem exp (h : IsGram K) : IsGram fun p q => Complex.exp (K p q) := by
  refine of_tendsto (K := fun n p q => ∑ m ∈ range n, K p q ^ m / m.factorial) (fun n => sum _ fun m _ => ?_)
    fun p q => tendsto_exp_series (K p q)
  exact ((h.pow m).smul (r := (m.factorial : ℝ)⁻¹) (by positivity)).congr fun _ _ => by push_cast; ring

end IsGram
end CollisionMemory
