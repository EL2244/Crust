import ModThree.Statements
import ModThree.Background.Cube
import ModThree.Background.Middle
import Shared.LinearAlgebra.Subspaces
import Shared.LinearAlgebra.Orthonormal
import Shared.Probability.Fourier.Polynomial

/-!
# Over the reals there is no advantage at all (Theorem 6.2)

Outputs are written as signs: the polynomial is `Q`, and parity is `χ = ±1`. An input is *right* if `Q = χ`, *wrong* if
`Q = -χ`, and *abandoned* otherwise. We find a weighting `K` that ignores the abandoned inputs, and under which right and
wrong must still balance.
-/

noncomputable section

namespace ModThree

open Finset Module Matrix

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] {d m ℓ : ℕ}

/-- A polynomial of degree less than `n` is orthogonal to parity. -/
theorem orthogonal_to_parity {g : (ι → Bool) → ℝ} (hg : HasCubeDegreeLE g m) (less : m < Fintype.card ι) :
    ∑ x, g x * sign (parity x) = 0 := by
  simp only [sum_eq_card_mul_ex_unif, ← signMonomial_univ]
  exact mul_eq_zero_of_right _ (Cube.degreeLE_iff_hasCubeDegreeLE.2 hg univ less)

/-- If the monomials of degree at most `m` are a fraction `κ` of all, a polynomial of degree `m` has at most a fraction
`κ` of its squared length at any one point. -/
theorem sq_le_of_degree {g : (ι → Bool) → ℝ} (hg : HasCubeDegreeLE g m) (x : ι → Bool) :
    g x ^ 2 ≤ (∑ w ∈ range (m + 1), (Fintype.card ι).choose w : ℕ) / 2 ^ Fintype.card ι * ∑ y, g y ^ 2 := by
  have expansion : ∑ S : Finset ι with #S < m + 1, Cube.coeff g S * Cube.chi S x = g x := by
    rw [sum_filter_of_ne fun S _ ne => ?_, Cube.sum_coeff_mul_chi]
    by_contra high
    exact left_ne_zero_of_mul ne (Cube.degreeLE_iff_hasCubeDegreeLE.2 hg S (by omega))
  rw [← expansion]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  simp only [Cube.chi_sq, sum_const, card_filter_card_lt, nsmul_eq_mul, mul_one]
  refine (mul_le_mul_of_nonneg_right (Cube.sum_coeff_sq_le g _) (Nat.cast_nonneg _)).trans_eq ?_
  rw [ex_unif, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- If the form `∑ w g h` is zero on `S`, then vanishing on the support of `w` costs `S` only half a dimension a point. -/
theorem exists_vanishing_subspace (S : Submodule ℝ (Ω → ℝ)) (w : Ω → ℝ)
    (isotropic : ∀ g ∈ S, ∀ h ∈ S, ∑ x, g x * (w x * h x) = 0) :
    ∃ U ≤ S, (∀ g ∈ U, ∀ x, w x ≠ 0 → g x = 0) ∧ 2 * finrank ℝ S ≤ 2 * finrank ℝ U + #{x | w x ≠ 0} := by
  let restrict : (Ω → ℝ) →ₗ[ℝ] {x // w x ≠ 0} → ℝ := LinearMap.funLeft ℝ ℝ Subtype.val
  refine ⟨S ⊓ LinearMap.ker restrict, inf_le_left, fun g hg x ne => congrFun (LinearMap.mem_ker.1 hg.2) ⟨x, ne⟩, ?_⟩
  have half := Submodule.finrank_add_finrank_le_of_le_perp (S := S.map restrict)
    (T := (S.map restrict).map (LinearMap.mulLeft ℝ fun x : {x // w x ≠ 0} => w x)) <| by
      rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      refine Submodule.mem_perp.2 ?_
      rintro _ ⟨g, hg, rfl⟩
      refine Eq.trans ?_ (isotropic g hg h hh)
      rw [← sum_filter_of_ne (p := (w · ≠ 0)) fun x _ ne => left_ne_zero_of_mul (right_ne_zero_of_mul ne)]
      exact (sum_subtype _ (by simp) fun x => g x * (w x * h x)).symm
  rw [Submodule.finrank_map_of_injective (f := LinearMap.mulLeft ℝ fun x : {x // w x ≠ 0} => w x)
    (fun g h eq => funext fun x => mul_left_cancel₀ x.2 (congrFun eq x)), Fintype.card_subtype] at half
  have := S.finrank_map_add_finrank_inf_ker restrict
  omega

/-- The weighting is `∑ gᵢ²` for an orthonormal basis of `U`. Its total is `dim U`, and it is nowhere above `κ`. -/
theorem exists_weighting (U : Submodule ℝ (Ω → ℝ)) {κ : ℝ} (nonneg : 0 ≤ κ)
    (flat : ∀ g ∈ U, ∀ x, g x ^ 2 ≤ κ * ∑ y, g y ^ 2) :
    ∃ g : Fin (finrank ℝ U) → Ω → ℝ, (∀ i, g i ∈ U) ∧ ∑ x, ∑ i, g i x ^ 2 = finrank ℝ U ∧ ∀ x, ∑ i, g i x ^ 2 ≤ κ := by
  obtain ⟨A, orthonormal, range⟩ := exists_isometry_range_eq (ι := Fin (finrank ℝ U)) U (by simp)
  have orthonormal : Aᵀ * A = 1 := by simpa using orthonormal
  have mem (c) : A *ᵥ c ∈ U := range.le ⟨c, rfl⟩
  refine ⟨fun i x => A x i, fun i => ?_, ?_, fun x => ?_⟩
  · exact range.le ⟨Pi.single i 1, funext fun x => by simp⟩
  · rw [sum_comm]
    simpa [Matrix.trace, Matrix.mul_apply, sq] using congrArg Matrix.trace orthonormal
  · have length : (A *ᵥ A x) ⬝ᵥ (A *ᵥ A x) = A x ⬝ᵥ A x := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, orthonormal, one_mulVec]
    have peak := flat _ (mem (A x)) x
    simp only [sq] at peak ⊢
    change (A x ⬝ᵥ A x) * (A x ⬝ᵥ A x) ≤ κ * ((A *ᵥ A x) ⬝ᵥ (A *ᵥ A x)) at peak
    rw [length] at peak
    exact not_lt.1 fun above : κ < A x ⬝ᵥ A x => peak.not_gt (mul_lt_mul_of_pos_right above (nonneg.trans_lt above))

/-- Theorem 6.2 on an odd number of bits. -/
theorem right_le_half (odd : Fintype.card ι = 2 * ℓ + 1) (large : 11 * d ^ 2 ≤ 2 * (ℓ + 1)) {Q : (ι → Bool) → ℝ}
    (hQ : HasCubeDegreeLE Q d) : (dens {x | Q x = sign (parity x)} : ℝ) ≤ 1 / 2 := by
  have le : d ≤ ℓ := by have := Nat.le_self_pow two_ne_zero d; omega
  -- The functions of degree less than `n / 2 - d` have a fraction `κ ≥ 1 / 4` of all dimensions.
  let low : Submodule ℝ ((ι → Bool) → ℝ) := lowDegreeIn cubePoint (ℓ - d)
  obtain ⟨κ, quarter, dim, flat⟩ : ∃ κ : ℝ, 1 / 4 ≤ κ ∧ finrank ℝ low = κ * 2 ^ Fintype.card ι ∧
      ∀ g ∈ low, ∀ x, g x ^ 2 ≤ κ * ∑ y, g y ^ 2 := by
    refine ⟨_, ?_, by rw [finrank_lowDegreeIn_cubePoint, div_mul_cancel₀ _ (by positivity)], fun g hg => sq_le_of_degree hg⟩
    have thin : d * middle ℓ ≤ 1 / 4 := mul_middle_le (by norm_num) <| by
      have : (11 * d ^ 2 : ℝ) ≤ 2 * (ℓ + 1) := by exact_mod_cast large
      linarith [sq_nonneg (d : ℝ)]
    rw [odd]
    linarith [(le_div_iff₀ (by positivity)).2 (le_sum_choose le)]
  -- Those that vanish on the abandoned inputs, where `Q² - 1` is not zero, give the weighting.
  obtain ⟨U, sub, vanishes, cost⟩ := exists_vanishing_subspace low (fun x => (Q x ^ 2 - 1) * sign (parity x))
    fun g hg h hh => (sum_congr rfl fun x _ => by ring).trans
      (orthogonal_to_parity (((hQ.pow 2).sub (.const 1)).mul (HasDegreeLEIn.mul hg hh)) (by omega))
  obtain ⟨g, mem, total, bounded⟩ := exists_weighting U (κ := κ) (by linarith) fun g hg => flat g (sub hg)
  have balanced := orthogonal_to_parity (hQ.mul (.sum (I := univ) fun i _ => HasDegreeLEIn.pow (sub (mem i)) 2)) (by omega)
  -- So the wrong inputs carry half of the weight. We sum an inequality that reads `0 ≤ 0` at a right input,
  -- `4K ≤ 4κ` at a wrong one, and `1 ≤ 4κ` at an abandoned one.
  have compare (x : ι → Bool) : 2 * (∑ i, g i x ^ 2 - (Q x * ∑ i, g i x ^ 2) * sign (parity x)) +
      (if (Q x ^ 2 - 1) * sign (parity x) ≠ 0 then 1 else 0) ≤ 4 * κ * (1 - if Q x = sign (parity x) then 1 else 0) := by
    by_cases abandoned : (Q x ^ 2 - 1) * sign (parity x) ≠ 0
    · rw [ite_eq_left abandoned, ite_eq_right fun right => abandoned (by simp [right, sq]),
        sum_eq_zero fun i _ => by simp [vanishes _ (mem i) x abandoned]]
      linarith
    · have answer : Q x = 1 ∨ Q x = -1 := by revert abandoned; cases parity x <;> simp <;> grind
      have := bounded x
      rcases answer with h | h <;> cases parity x <;> norm_num [h] <;> linarith
  have summed := sum_le_sum (s := univ) fun x _ => compare x
  simp only [sum_add_distrib, ← mul_sum univ _ (2 : ℝ), ← mul_sum univ _ (4 * κ), sum_sub_distrib, total,
    balanced, sum_boole, sum_const, card_univ, nsmul_eq_mul] at summed
  have cost := (Nat.cast_le (α := ℝ)).2 cost
  have size : (Fintype.card (ι → Bool) : ℝ) = 2 ^ Fintype.card ι := by simp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, dim] at cost
  rw [nnratCast_dens, div_le_iff₀ (by rw [size]; positivity)]
  rw [size] at summed ⊢
  exact le_of_mul_le_mul_left (a := κ) (by linarith) (by linarith)

/-- **Theorem 6.2.** If `n` is even, fix one bit. -/
theorem no_real_advantage : NoRealAdvantage := fun n d P pos large hP => by
  have := Nat.pow_pos (n := 2) pos
  exact dens_eq_parity_le (κ := Fin (2 * ((n - 1) / 2) + 1)) hP (by simp only [Fintype.card_fin]; omega) fun Q =>
    right_le_half (Fintype.card_fin _) (by omega)

end ModThree
