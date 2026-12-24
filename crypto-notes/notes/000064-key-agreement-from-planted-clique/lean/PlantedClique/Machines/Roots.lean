import PlantedClique.Machines.Powers
import PlantedClique.Signs.Completion

/-!
# Square roots of matrices near the identity

Both protocols take a square root of a matrix that is close to the identity. The paper uses two iterations for this, one
in Lemma 13.6 and one in Construction 14.15. We use the binomial series of 1 / √(1 - x) for both. Its error is bounded
first for a number `x`, and then for a symmetric matrix through its eigenvalues.
-/

noncomputable section

namespace PlantedClique

open Complexity Finset

/-! ## The binomial series -/

/-- The coefficient of `x ^ j` in 1 / √(1 - x). -/
private def rootCoefficient (j : ℕ) : ℝ := Ring.multichoose (1 / 2) j

/-- A machine computes it as a product. -/
private theorem rootCoefficient_eq (j : ℕ) :
    rootCoefficient j = ∏ i ∈ range j, ((2 * i + 1 : ℕ) : ℝ) / (2 * i + 2 : ℕ) := by
  rw [rootCoefficient, ← nsmul_right_inj j.factorial_ne_zero, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul]
  induction j with
  | zero => simp
  | succ j ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ, Nat.factorial_succ]; push_cast; field

/-- For `|x| ≤ 1 / 2`, the first `k + 1` terms give `k` digits of 1 / √(1 - x), since no coefficient exceeds 1. -/
private theorem abs_series_sub_le (k : ℕ) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |∑ j ∈ range (k + 1), rootCoefficient j * x ^ j - (√(1 - x))⁻¹| ≤ 1 / 2 ^ k := by
  have inside : x ∈ Metric.eball 0 1 := by simpa [Real.enorm_eq_ofReal_abs] using hx.trans_lt one_half_lt_one
  have series : HasSum (fun j => rootCoefficient j * x ^ j) (√(1 - x))⁻¹ := by
    simpa [rootCoefficient, Ring.multichoose_eq, Real.sqrt_eq_rpow, mul_comm]
      using (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum inside
  have coefficient (j : ℕ) : |rootCoefficient j| ≤ 1 := by
    rw [rootCoefficient_eq, abs_of_nonneg (by positivity)]
    exact prod_le_one₀ (fun _ _ => by positivity) fun i _ => div_le_one_of_le₀ (by gcongr; omega) (by positivity)
  have term (j : ℕ) : ‖rootCoefficient j * x ^ j‖ ≤ 1 * (1 / 2) ^ j := by
    grw [Real.norm_eq_abs, abs_mul, abs_pow, coefficient, hx]
  calc _ ≤ 1 * (1 / 2) ^ (k + 1) / (1 - 1 / 2) := norm_sub_le_of_geometric_bound_of_hasSum one_half_lt_one term series _
    _ = (1 / 2 ^ k : ℝ) := by rw [one_div_pow]; field

/-! ## Matrices -/

open Matrix

section

variable {I : Type} [Fintype I] [DecidableEq I] {E : Matrix I I ℝ}

/-- The same holds for each entry of a symmetric matrix of norm at most 1/2. The matrix `cfc f E` is `E` with `f`
applied to its eigenvalues. -/
private theorem abs_series_apply_sub_le (hE : E.IsHermitian) (small : E.opNorm ≤ 1 / 2) (k : ℕ) (i i' : I) :
    |∑ j ∈ range (k + 1), rootCoefficient j * (E ^ j) i i' - cfc (fun x => (√(1 - x))⁻¹) E i i'| ≤ 1 / 2 ^ k := by
  have error := hE.opNorm_cfc_le (f := fun x => ∑ j ∈ range (k + 1), rootCoefficient j * x ^ j - (√(1 - x))⁻¹)
    (by positivity) fun l => abs_series_sub_le k ((hE.abs_eigenvalues_le_opNorm l).trans small)
  simpa only [hE.cfc_sub, hE.cfc_sum, hE.cfc_const_mul, hE.cfc_pow_id, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs] using (norm_apply_le_opNorm _ i i').trans error

private theorem sqrt_one_sub (hE : E.IsHermitian) (small : E.opNorm ≤ 1 / 2) :
    (1 - E).sqrt = (1 - E) * cfc (fun x => (√(1 - x))⁻¹) E := by
  have linear : 1 - E = cfc (fun x : ℝ => 1 - x) E := by rw [hE.cfc_sub, hE.cfc_one, hE.cfc_id]
  have nonneg : (cfc (fun x : ℝ => 1 - x) E).PosSemidef :=
    hE.posSemidef_cfc fun l => by linarith [le_of_abs_le (hE.abs_eigenvalues_le_opNorm l)]
  rw [linear, nonneg.sqrt_eq_cfc, hE.cfc_cfc, ← hE.cfc_mul]
  simp only [← div_eq_mul_inv, Real.div_sqrt]

end

universe u

variable {α : Type u} {e : α → Tree} {I J : α → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
  [∀ a, Coded (J a)] [∀ a, Fintype (J a)] {i i' : ∀ a, I a} {E : ∀ a, Matrix (I a) (I a) ℝ}
  {A : ∀ a, Matrix (I a) (J a) ℝ}

/-- A machine can compute 1 / √(1 - E), for a symmetric matrix `E` of norm at most 1/2. -/
theorem RealTime.inv_sqrt_one_sub (symmetric : ∀ a, (E a).IsHermitian) (small : ∀ a, (E a).opNorm ≤ 1 / 2)
    (hI : Listed e I) (hE : RealTime (ext (ext e I) (I ·.1)) fun ⟨⟨a, u⟩, v⟩ => E a u v) (hi : PTime e i)
    (hi' : PTime e i') : RealTime e fun a => cfc (fun x => (√(1 - x))⁻¹) (E a) (i a) (i' a) := by
  dsimp only at hE
  refine of_limit ?_ fun a k => abs_series_apply_sub_le (symmetric a) (small a) k (i a) (i' a)
  simp only [rootCoefficient_eq]
  polytime

/-- A machine can compute the completion A′ = √(1 - A Aᵀ), once `A` has been shrunk to a norm of at most 1/2. -/
@[ptime] theorem RealTime.complement_shrink (hI : Listed e I) (hJ : Listed e J)
    (hA : RealTime (ext (ext e I) (J ·.1)) fun ⟨⟨a, u⟩, v⟩ => A a u v) (hi : PTime e i) (hi' : PTime e i') :
    RealTime e fun a => complement (shrink (A a)) (i a) (i' a) := by
  dsimp only at hA
  -- The machine computes the entries of the shrunk matrix, and then those of its Gram matrix `E`.
  have shrunk : RealTime (ext (ext e I) (J ·.1)) fun p => shrink (A p.1.1) p.1.2 p.2 := by polytime
  obtain ⟨E, gram, hE⟩ : ∃ E : ∀ a, Matrix (I a) (I a) ℝ, (∀ a, E a = shrink (A a) * (shrink (A a))ᵀ) ∧
      RealTime (ext (ext e I) (I ·.1)) fun p => E p.1.1 p.1.2 p.2 := ⟨_, fun _ => rfl, by polytime⟩
  have symmetric (a) : (E a).IsHermitian := gram a ▸ isHermitian_mul_conjTranspose_self _
  have small (a) : (E a).opNorm ≤ 1 / 2 := gram a ▸
    (opNorm_mul_le_of_le (opNorm_shrink_le _) ((opNorm_transpose _).trans_le (opNorm_shrink_le _))).trans (by norm_num)
  -- The square root of 1 - E is 1 - E times the inverse square root.
  simp only [complement, ← gram, sqrt_one_sub (symmetric _) (small _)]
  exact matrix_mul hI (by polytime)
    (inv_sqrt_one_sub (symmetric ·.1) (small ·.1) (by polytime) (by polytime) .var hi'.weaken)

end PlantedClique
