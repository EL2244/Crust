import PartitionRank.Solutions.Interpolation
import Shared.Algebra.MvPolynomial.Dimension
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Basic

/-!
# Solutions of bounded degree nearly fill the kernel (Section 5)

A space `N` of polynomial vectors of degree less than `B` is determined by its values on a grid, so
`dim N ≤ B^d · E dim N(α)`. The paper applies this to the space of solutions, and counts the equations by the generic
rank (Lemma 5.1). We apply it a second time instead, to the space of all products `L f`, whose values at `α` lie in the
image of `L(α)`. Generic rank is then not needed. The price is the hypothesis `2B ≤ Q` in place of `B ≤ Q`, which the
paper's degrees satisfy.
-/

noncomputable section

namespace PartitionRank

open Finset Function MvPolynomial Module Matrix

variable {ι σ μ K A : Type} [Field K] [CommRing A] [Algebra K A]

variable (ι σ K) in
/-- Vectors of polynomials with degree less than `B` in each variable (for `B > 0`). -/
def degreeLT (B : ℕ) : Submodule K (σ → MvPolynomial ι K) :=
  LinearMap.range ((restrictDegree ι K (B - 1)).subtype.compLeft σ)

theorem mem_degreeLT {B : ℕ} (hB : 0 < B) {f : σ → MvPolynomial ι K} :
    f ∈ degreeLT ι σ K B ↔ ∀ a i, (f a).degreeOf i < B := by
  simp only [← Nat.le_sub_one_iff_lt hB, ← mem_restrictDegree_iff_degreeOf]
  exact ⟨fun ⟨g, hg⟩ a => hg ▸ (g a).2, fun h => ⟨fun a => ⟨f a, h a⟩, rfl⟩⟩

/-- The values of the vectors of `N` under `φ`. These are the paper's `N(α)` and `N(α + e)`. -/
abbrev values (φ : MvPolynomial ι K →ₐ[K] A) (N : Submodule K (σ → MvPolynomial ι K)) : Submodule K (σ → A) :=
  N.map (φ.toLinearMap.compLeft σ)

variable [Fintype σ]

/-- The solutions of `L f = 0` that have degree less than `B` in each variable. -/
def solutions (L : Matrix μ σ (MvPolynomial ι K)) (B : ℕ) : Submodule K (σ → MvPolynomial ι K) :=
  degreeLT ι σ K B ⊓ LinearMap.ker (L.mulVecLin.restrictScalars K)

variable [Fintype ι]

instance (B : ℕ) : Module.Finite K (degreeLT ι σ K B) := Module.Finite.range _

theorem finrank_degreeLT {B : ℕ} (hB : 0 < B) : finrank K (degreeLT ι σ K B) = Fintype.card σ * B ^ Fintype.card ι := by
  rw [degreeLT, LinearMap.finrank_range_of_inj fun f g h => _root_.funext fun a => Subtype.ext (congrFun h a)]
  simp [finrank_pi_fintype, finrank_restrictDegree, Nat.sub_add_cancel hB]

variable [Fintype K]

instance (L : Matrix μ σ (MvPolynomial ι K)) (B : ℕ) : Finite (solutions L B) :=
  have : Module.Finite K (solutions L B) := Submodule.finiteDimensional_inf_left _ _
  Module.finite_of_finite K

variable [DecidableEq ι]

/-- **The grid argument.** A space that is determined by its values on every grid has, at a random point, at least its
share of its dimension. -/
theorem finrank_le_mul_ex_values [Finite A] {φ : (ι → K) → MvPolynomial ι K →ₐ[K] A} {b B : ℕ} (hφ : Interpolates φ b B)
    (hB : 0 < B) (room : b ≤ Fintype.card K) {N : Submodule K (σ → MvPolynomial ι K)} (hN : N ≤ degreeLT ι σ K B) :
    (finrank K N : ℝ) ≤ b ^ Fintype.card ι * (unif (ι → K)).ex fun α => finrank K (values (φ α) N) := by
  obtain ⟨γ⟩ : Nonempty (Fin b ↪ K) := Embedding.nonempty_of_card_le (by simpa)
  have grid (α : ι → K) : (finrank K N : ℝ) ≤ ∑ l : ι → Fin b, (finrank K (values (φ (α + γ ∘ l)) N) : ℝ) := by
    rw [← Nat.cast_sum, Nat.cast_le, ← finrank_pi_fintype]
    refine LinearMap.finrank_le_finrank_of_injective (f := .pi fun l => LinearMap.submoduleMap _ N)
      ((injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (_root_.funext fun a => ?_))
    exact hφ _ ((mem_degreeLT hB).1 (hN f.2) a) (fun i j => α i + γ j)
      (fun i => (add_right_injective _).comp γ.injective) fun l => congrArg (fun v => (v l).1 a) hf
  refine ((unif (ι → K)).const_le_ex grid).trans_eq ?_
  rw [Law.ex_sum, sum_congr rfl fun l _ =>
    ex_unif_comp (law_add_right (γ ∘ l)) fun α => (finrank K (values (φ α) N) : ℝ)]
  simp

variable [Fintype μ]

/-- The rank of `L(α)` at a random point, which the paper calls `ρ`. -/
def meanRank (L : Matrix μ σ (MvPolynomial ι K)) : ℝ := (unif (ι → K)).ex fun α => (L.map (aeval (R := K) α)).rank

/-- Counting equations. If the entries of `L` have degree at most `δ`, then `L f = 0` amounts to at most
`(B + δ)^d ρ` conditions on the `n B^d` coefficients of `f`. -/
theorem le_finrank_solutions {L : Matrix μ σ (MvPolynomial ι K)} {B δ : ℕ} (hB : 0 < B) (room : B + δ ≤ Fintype.card K)
    (degree : ∀ w a i, (L w a).degreeOf i ≤ δ) :
    Fintype.card σ * B ^ Fintype.card ι - (B + δ) ^ Fintype.card ι * meanRank L ≤ finrank K (solutions L B) := by
  let products := (degreeLT ι σ K B).map (L.mulVecLin.restrictScalars K)
  have count : (finrank K products + finrank K (solutions L B) : ℝ) = Fintype.card σ * B ^ Fintype.card ι :=
    mod_cast (Submodule.finrank_map_add_finrank_inf_ker _ _).trans (finrank_degreeLT hB)
  have low : products ≤ degreeLT ι μ K (B + δ) := by
    rintro _ ⟨f, hf, rfl⟩
    refine (mem_degreeLT (by omega)).2 fun w i => (Nat.le_sub_one_iff_lt (by omega)).1 ?_
    refine degreeOf_finsetSum_le fun a _ => (degreeOf_mul_le i (L w a) (f a)).trans ?_
    have := degree w a i
    have := (mem_degreeLT hB).1 hf a i
    omega
  have image (α : ι → K) : finrank K (values (aeval α) products) ≤ (L.map (aeval (R := K) α)).rank := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨_, ⟨f, -, rfl⟩, rfl⟩
    exact ⟨fun a => aeval α (f a), _root_.funext fun w => by simp [mulVec, dotProduct, map_sum]⟩
  have few : (finrank K products : ℝ) ≤ (B + δ : ℕ) ^ Fintype.card ι * meanRank L :=
    (finrank_le_mul_ex_values (interpolates_aeval _) (by omega) room low).trans
      (mul_le_mul_of_nonneg_left (Law.ex_mono _ fun α => mod_cast image α) (by positivity))
  push_cast at few
  linarith

/-- **Lemma 5.2.** If the solutions may have a much higher degree than the entries of `L`, then on average over `α`
their values at `α` miss only `(1 + η) ρ` dimensions, and their values at `α + e` miss only `2^d` times as many. -/
theorem solutions_nearly_fill [Nonempty ι] {L : Matrix μ σ (MvPolynomial ι K)} {η : ℝ} {B δ : ℕ} (hη : η ≤ 1)
    (hB : 0 < B) (even : 2 ∣ B) (room : 2 * B ≤ Fintype.card K) (degree : ∀ w a i, (L w a).degreeOf i ≤ δ)
    (much_higher : 4 * Fintype.card ι * δ ≤ η * B) :
    (Fintype.card σ - (1 + η) * meanRank L ≤
      (unif _).ex fun α : ι → K => finrank K (values (aeval α) (solutions L B))) ∧
    2 ^ Fintype.card ι * (Fintype.card σ - (1 + η) * meanRank L) ≤
      (unif _).ex fun α : ι → K => finrank K (values (jetAt α) (solutions L B)) := by
  have B_pos : (0 : ℝ) < B := mod_cast hB
  have δ_le : δ ≤ B := by
    have : 4 * Fintype.card ι * δ ≤ B := mod_cast much_higher.trans (mul_le_of_le_one_left B_pos.le hη)
    exact (Nat.le_mul_of_pos_left δ (Nat.mul_pos four_pos Fintype.card_pos)).trans this
  have growth : (B + δ : ℝ) ^ Fintype.card ι ≤ B ^ Fintype.card ι * (1 + η) := by
    have small : 2 * Fintype.card ι * (δ / B : ℝ) ≤ η := by
      rw [← mul_div_assoc, div_le_iff₀ B_pos]
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) δ.cast_nonneg]
    rw [show (B + δ : ℝ) = B * (1 + δ / B) by field_simp, mul_pow]
    gcongr _ * ?_
    exact (Real.one_add_pow_le_one_add_two_mul (by positivity) (by linarith)).trans (by linarith)
  -- Equation (5.1).
  have large : B ^ Fintype.card ι * (Fintype.card σ - (1 + η) * meanRank L) ≤ finrank K (solutions L B) := by
    have : 0 ≤ meanRank L := Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _
    linarith [le_finrank_solutions hB (by omega) degree, mul_le_mul_of_nonneg_right growth this]
  constructor
  · exact le_of_mul_le_mul_left
      (large.trans (finrank_le_mul_ex_values (interpolates_aeval B) hB (by omega) inf_le_left)) (pow_pos B_pos _)
  · obtain ⟨b, rfl⟩ := even
    have grid := large.trans (finrank_le_mul_ex_values (interpolates_jetAt b) hB (by omega) inf_le_left)
    refine le_of_mul_le_mul_left (le_trans ?_ grid) (pow_pos (Nat.cast_pos.2 (by omega)) _)
    push_cast
    rw [mul_pow]
    linarith

end PartitionRank
