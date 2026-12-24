import OrDegree.Growth.Hilbert
import OrDegree.Growth.Prediction

/-!
# Lemma 4.2: the mean of `g`

The mean of `g` is a weighted trace of the projection `Π` onto `V_B`. Lemma 4.1 bounds the part of the trace that comes
from the degrees up to `j`, and a weighted sum over `j` gives the lemma.
-/

noncomputable section

namespace OrDegree

open Finset Module RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℝ} {k : ℕ} {B : Set (ι → Bool)}

/-- The vector whose inner product with each `vₓ` is `q x`. -/
def dualVec (t : ℝ) : ((ι → Bool) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Finset ι) where
  toFun q := .toLp 2 fun S => Cube.coeff q S / √(weight t S)
  map_add' q q' := PiLp.ext fun S => (congrArg (· / _) (Cube.coeff_add q q' S)).trans (add_div _ _ _)
  map_smul' c q := PiLp.ext fun S => (congrArg (· / _) (Cube.coeff_const_mul c q S)).trans (mul_div_assoc _ _ _)

omit [DecidableEq ι] in
theorem inner_pointVec_dualVec (ht : 0 < t) (q : (ι → Bool) → ℝ) (x : ι → Bool) : ⟪pointVec t x, dualVec t q⟫ = q x := by
  rw [← Cube.sum_coeff_mul_chi q x]
  refine sum_congr rfl fun S _ => ?_
  change Cube.coeff q S / √(weight t S) * (√(weight t S) * _) = _
  rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.2 (weight_pos ht S)).ne']

omit [DecidableEq ι] in
/-- A polynomial that vanishes on `B` gives a direction orthogonal to `V_B`. -/
theorem dualVec_mem_orthogonal (ht : 0 < t) {q : (ι → Bool) → ℝ} (zero : ∀ x ∈ B, q x = 0) :
    dualVec t q ∈ (revealed t B)ᗮ := by
  refine (Submodule.isOrtho_span.2 ?_).ge (Submodule.mem_span_singleton_self _)
  rintro _ ⟨x, hx, rfl⟩ _ rfl
  rw [inner_pointVec_dualVec ht, zero x hx]

/-- The degrees up to `j` contribute at most `hⱼ` to the trace of `Π`. For the polynomials of degree `j` that vanish on `B`
give `Nⱼ - hⱼ` directions among these coordinates that are orthogonal to `V_B`. -/
theorem partial_trace_le (ht : 0 < t) (B : Set (ι → Bool)) (j : ℕ) :
    ∑ S with #S ≤ j, projDiag (revealed t B) S ≤ hilbert B j := by
  let vanishing := 𝓟 ι j ⊓ LinearMap.ker (valuesOn B)
  have injective : Function.Injective (dualVec (ι := ι) t) := fun q q' h => funext fun x => by
    rw [← inner_pointVec_dualVec ht q, h, inner_pointVec_dualVec ht]
  have dim : (hilbert B j + finrank ℝ (vanishing.map (dualVec t)) : ℝ) = numMonomials ι j := by
    rw [← (Submodule.equivMapOfInjective _ injective vanishing).finrank_eq, ← finrank_𝓟]
    exact_mod_cast (𝓟 ι j).finrank_map_add_finrank_inf_ker (valuesOn B)
  have trace : finrank ℝ (vanishing.map (dualVec t)) ≤ ∑ S with #S ≤ j, projDiag (revealed t B)ᗮ S := by
    rw [sum_filter]
    refine finrank_le_sum _ _ (fun S => ite_nonneg (projDiag_nonneg S) le_rfl) ?_
    rintro _ ⟨q, ⟨low, zero⟩, rfl⟩ S
    split_ifs with hS
    · exact sq_apply_le_of_mem (dualVec_mem_orthogonal ht (mem_ker_valuesOn.1 zero)) S
    · simp [dualVec, Cube.degreeLE_iff_hasCubeDegreeLE.2 low S (not_le.1 hS)]
  simp only [projDiag_orthogonal] at trace
  rw [sum_sub_distrib, sum_const, nsmul_one, ← numMonomials] at trace
  linarith

/-- Summation by parts: a sum with geometric weights is a positive combination of partial sums. -/
theorem hasSum_partial_sums {α : Type} [Fintype α] (h0 : 0 ≤ t) (h1 : t < 1) (level : α → ℕ) (p : α → ℝ) :
    HasSum (fun j => (1 - t) * t ^ j * ∑ a with level a ≤ j, p a) (∑ a, t ^ level a * p a) := by
  simp only [sum_filter, Finset.mul_sum]
  refine hasSum_sum fun a _ => ?_
  rw [← hasSum_nat_add_iff' (level a), sum_eq_zero fun j hj => by rw [ite_eq_right (mem_range.1 hj).not_ge, mul_zero], sub_zero]
  convert! (hasSum_geometric_of_lt_one h0 h1).mul_left ((1 - t) * t ^ level a * p a) using 1
  · ext j
    rw [ite_eq_left (Nat.le_add_left _ _)]
    ring
  · field_simp [(sub_pos.2 h1).ne']

/-- **Lemma 4.2.** For a support of degree `k`, the mean of `g` is at most `μ(B) / tᵏ`. -/
theorem ex_explained_le (hB : IsSupport k B) (h0 : 0 < t) (h1 : t < 1) :
    (unif (ι → Bool)).ex (explained t B) ≤ μ B / t ^ k := by
  have by_parts : ∑ S, t ^ #S * projDiag (revealed t B) S ≤ ∑ S : Finset ι, t ^ (#S - k) * μ B := by
    refine hasSum_le (fun j => ?_) (hasSum_partial_sums h0.le h1 card _) (hasSum_partial_sums h0.le h1 (#· - k) _)
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sub_nonneg.2 h1.le) (pow_nonneg h0.le j))
    calc ∑ S with #S ≤ j, projDiag (revealed t B) S ≤ hilbert B j := partial_trace_le h0 B j
      _ ≤ μ B * numMonomials ι (j + k) := hilbert_le hB j
      _ = _ := by simp [numMonomials, mul_comm]
  have shift (S : Finset ι) : t ^ (#S - k) ≤ t ^ #S / t ^ k := by
    rw [le_div_iff₀ (pow_pos h0 k), ← pow_add]
    exact pow_le_pow_of_le_one h0.le h1.le (by omega)
  calc (unif (ι → Bool)).ex (explained t B) = ∑ S, weight t S * projDiag (revealed t B) S := by
        simp only [projDiag_eq_norm_sq]
        exact ex_norm_sq_pointVec h0 _
    _ = (∑ S, t ^ #S * projDiag (revealed t B) S) / (1 + t) ^ Fintype.card ι := by
        simp only [weight, sum_div, div_mul_eq_mul_div]
    _ ≤ (∑ S : Finset ι, t ^ #S / t ^ k * μ B) / (1 + t) ^ Fintype.card ι :=
        div_le_div_of_nonneg_right
          (by_parts.trans (sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (shift S) (μ_nonneg B))) (by positivity)
    _ = (∑ S : Finset ι, weight t S) * (μ B / t ^ k) := by
        rw [sum_div, Finset.sum_mul]
        exact sum_congr rfl fun S _ => by rw [weight]; ring
    _ = _ := by rw [sum_weight h0, one_mul]

end OrDegree
