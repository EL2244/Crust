import QuantumEvenMansour.Basic.Lengths

/-! # Inner products and projections of real functions on a finite set -/

noncomputable section
namespace QuantumEvenMansour.Waves
open Finset
open scoped BigOperators
variable {ι Ω : Type}

/-! ## Linear combinations -/

/-- The linear combinations of the functions `k i`. -/
abbrev combine [Fintype ι] (k : ι → Ω → ℝ) : (ι → ℝ) →ₗ[ℝ] Ω → ℝ := Fintype.linearCombination ℝ k

theorem combine_apply [Fintype ι] (k : ι → Ω → ℝ) (g : ι → ℝ) (ω : Ω) : combine k g ω = ∑ i, g i * k i ω :=
  Finset.sum_apply ω univ fun i => g i • k i

theorem combine_mem [Fintype ι] {V : Submodule ℝ (Ω → ℝ)} {k : ι → Ω → ℝ} {g : ι → ℝ} (h : ∀ i, g i ≠ 0 → k i ∈ V) :
    combine k g ∈ V := by
  refine V.sum_mem fun i _ => ?_
  by_cases zero : g i = 0
  · simp [zero]
  · exact V.smul_mem _ (h i zero)

/-! ## The inner product -/

variable [Fintype Ω] {V V' : Submodule ℝ (Ω → ℝ)} {u : Ω → ℝ}

/-- The mean of the product. This is Mathlib's `⟪f, g⟫ₙ_[ℝ]`. -/
scoped notation "⟪" f ", " g "⟫" => RCLike.wInner (𝕜 := ℝ) RCLike.cWeight f g

export RCLike (wInner_zero_left wInner_add_left wInner_sub_left wInner_sub_right)

theorem inner_eq_expect (f g : Ω → ℝ) : ⟪f, g⟫ = 𝔼 ω, f ω * g ω := by
  simp [RCLike.wInner_cWeight_eq_expect, mul_comm]

theorem inner_comm (f g : Ω → ℝ) : ⟪f, g⟫ = ⟪g, f⟫ := RCLike.conj_wInner_symm (𝕜 := ℝ) _ f g

theorem smul_inner (a : ℝ) (f u : Ω → ℝ) : ⟪a • f, u⟫ = a * ⟪f, u⟫ := (RCLike.mul_wInner_left a _ f u).symm

theorem inner_sum_left (s : Finset ι) (k : ι → Ω → ℝ) (f : Ω → ℝ) : ⟪∑ i ∈ s, k i, f⟫ = ∑ i ∈ s, ⟪k i, f⟫ := by
  simp only [inner_eq_expect, Finset.sum_apply, sum_mul, expect_sum_comm]

theorem combine_inner [Fintype ι] (k : ι → Ω → ℝ) (g : ι → ℝ) (f : Ω → ℝ) : ⟪combine k g, f⟫ = ∑ i, g i * ⟪k i, f⟫ := by
  simp only [Fintype.linearCombination_apply, inner_sum_left, smul_inner]

theorem inner_self (f : Ω → ℝ) : ⟪f, f⟫ = 𝔼 ω, f ω ^ 2 := by simp only [inner_eq_expect, sq]

theorem self_inner_nonneg (f : Ω → ℝ) : 0 ≤ ⟪f, f⟫ := by
  rw [inner_self]
  positivity

theorem eq_zero_of_inner_self {f : Ω → ℝ} (h : ⟪f, f⟫ = 0) : f = 0 := by
  rw [inner_self, expect_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h
  exact funext fun ω => sq_eq_zero_iff.1 (h ω (mem_univ ω))

theorem inner_sq_le (f g : Ω → ℝ) : ⟪f, g⟫ ^ 2 ≤ ⟪f, f⟫ * ⟪g, g⟫ := by
  rw [inner_self, inner_self, inner_eq_expect]
  exact expect_mul_sq_le_sq_mul_sq _ f g

theorem inner_eq_zero_of_mem_span {s : Set (Ω → ℝ)} {f : Ω → ℝ} (h : ∀ v ∈ s, ⟪v, f⟫ = 0) (hu : u ∈ Submodule.span ℝ s) :
    ⟪u, f⟫ = 0 := by
  induction hu using Submodule.span_induction <;> simp [wInner_add_left, smul_inner, *]

/-! ## Projections -/

/-- `V` as a subspace of Euclidean space. -/
abbrev euclidean (V : Submodule ℝ (Ω → ℝ)) : Submodule ℝ (EuclideanSpace ℝ Ω) :=
  V.comap (WithLp.linearEquiv 2 ℝ (Ω → ℝ)).toLinearMap

/-- The orthogonal projection onto `V`. -/
def proj (V : Submodule ℝ (Ω → ℝ)) (f : Ω → ℝ) : Ω → ℝ := ((euclidean V).starProjection (.toLp 2 f)).ofLp

theorem proj_mem (V : Submodule ℝ (Ω → ℝ)) (f : Ω → ℝ) : proj V f ∈ V := (euclidean V).starProjection_apply_mem _

theorem inner_proj (hu : u ∈ V) (f : Ω → ℝ) : ⟪u, proj V f⟫ = ⟪u, f⟫ := by
  simp only [RCLike.wInner_cWeight_eq_smul_wInner_one, RCLike.wInner_one_eq_inner, proj, WithLp.toLp_ofLp]
  rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (by exact hu)]

attribute [irreducible] proj

/-- For `V ≤ V'`, the part of `f` that lies in `V'` and is orthogonal to `V`. -/
def part (V V' : Submodule ℝ (Ω → ℝ)) (f : Ω → ℝ) : Ω → ℝ := proj V' f - proj V f

theorem part_mem (le : V ≤ V') (f : Ω → ℝ) : part V V' f ∈ V' := V'.sub_mem (proj_mem _ f) (le (proj_mem _ f))

theorem inner_part (hu : u ∈ V') (f : Ω → ℝ) : ⟪u, part V V' f⟫ = ⟪u, f⟫ - ⟪u, proj V f⟫ := by
  rw [part, wInner_sub_right, inner_proj hu]

theorem inner_part_eq_zero (le : V ≤ V') (hu : u ∈ V) (f : Ω → ℝ) : ⟪u, part V V' f⟫ = 0 := by
  rw [inner_part (le hu), inner_proj hu, sub_self]

theorem proj_inner (V : Submodule ℝ (Ω → ℝ)) (u f : Ω → ℝ) : ⟪proj V u, f⟫ = ⟪u, proj V f⟫ := by
  rw [← inner_proj (proj_mem V u), inner_comm, inner_proj (proj_mem V f), inner_comm]

/-- Pythagoras. -/
theorem inner_part_self (le : V ≤ V') (f : Ω → ℝ) : ⟪part V V' f, part V V' f⟫ = ⟪proj V' f, f⟫ - ⟪proj V f, f⟫ := by
  rw [inner_part (part_mem le f), inner_comm _ (proj V f), inner_part_eq_zero le (proj_mem V f), sub_zero, part,
    wInner_sub_left]

/-- Bessel's inequality for the parts of `f` along a chain of subspaces. -/
theorem sum_inner_part_le {V : ℕ → Submodule ℝ (Ω → ℝ)} (chain : ∀ t, V t ≤ V (t + 1)) (f : Ω → ℝ) (n : ℕ) :
    ∑ t ∈ range n, ⟪part (V t) (V (t + 1)) f, part (V t) (V (t + 1)) f⟫ ≤ ⟪f, f⟫ := by
  simp only [inner_part_self (chain _)]
  rw [sum_range_sub fun t => ⟪proj (V t) f, f⟫]
  have first := self_inner_nonneg (proj (V 0) f)
  have last := self_inner_nonneg (f - proj (V n) f)
  rw [inner_proj (proj_mem _ f)] at first
  rw [wInner_sub_left, wInner_sub_right, wInner_sub_right, inner_proj (proj_mem _ f), inner_comm f (proj _ f)] at last
  linarith

/-- Projecting onto `V` commutes with multiplying by a function that preserves `V`. -/
theorem proj_mul {φ : Ω → ℝ} (preserves : ∀ u ∈ V, φ * u ∈ V) (f : Ω → ℝ) : proj V (φ * f) = φ * proj V f := by
  have move (u g : Ω → ℝ) : ⟪u, φ * g⟫ = ⟪φ * u, g⟫ := by simp only [inner_eq_expect, Pi.mul_apply, mul_left_comm, mul_assoc]
  have orthogonal (u) (hu : u ∈ V) : ⟪u, proj V (φ * f) - φ * proj V f⟫ = 0 := by
    rw [wInner_sub_right, inner_proj hu, move, move, inner_proj (preserves u hu), sub_self]
  exact sub_eq_zero.1 (eq_zero_of_inner_self (orthogonal _ (V.sub_mem (proj_mem _ _) (preserves _ (proj_mem _ _)))))

end QuantumEvenMansour.Waves
