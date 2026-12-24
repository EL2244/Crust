import Froberg.Statements
import Froberg.Background.ChangeOfRing
import Froberg.Elementary.Comparison
import Froberg.Quadrics.Mixing
import Froberg.Quadrics.MakingFree
import Froberg.Quadrics.ProductRule
/-!
# The differential inequality (Section 6)

The product rule for K = (1 + z)^n ∏ᵢ (1 - z^dᵢ) can be arranged with no minus signs:

    n K = (1 + z) (K' + G K),    where G = ∑ᵢ dᵢ z^(dᵢ-1) / (1 - z^dᵢ).

The derivative of a tuple imitates the right side. As tuples can also be mixed, the comparison of the best tuple
with its own derivative shows that every tuple has a series of at least [K]₊.
-/
noncomputable section
namespace Froberg
open Module PowerSeries
universe u

variable {F α : Type*} [Field F] [Fintype α] {n : ℕ} {d : α → ℕ}

/-! ## The operator on series -/

/-- The operator H ↦ (1 + z) (H' + G H). -/
def differentiate (d : α → ℕ) : PowerSeries ℝ →ₗ[ℝ] PowerSeries ℝ :=
  .mulLeft ℝ (1 + z) ∘ₗ ((d⁄dz).toLinearMap + .mulLeft ℝ (lossSeries d))

theorem differentiate_apply (H : PowerSeries ℝ) : differentiate d H = (1 + z) * (d⁄dz H + lossSeries d * H) := rfl

theorem lossSeries_nonneg (hd : ∀ i, 1 ≤ d i) : 0 ≼ lossSeries d := by
  simpa [lossSeries] using CoeffLE.sum (s := Finset.univ) fun i _ =>
    (nonneg_mul (nonneg_z_pow (d i - 1)) (nonneg_inv_one_sub (hd i))).smul (Nat.cast_nonneg (d i))

/-- It has no minus signs. -/
theorem differentiate_isAveraging (hd : ∀ i, 1 ≤ d i) : IsAveraging (differentiate d) := by
  intro H e nonneg pos
  have loss := coeff_mul_nonneg (nonneg_mul nonneg_one_add_z (lossSeries_nonneg hd)) nonneg
  have := nonneg e le_rfl
  rw [show differentiate d H = d⁄dz H + z * d⁄dz H + (1 + z) * lossSeries d * H by rw [differentiate_apply]; ring,
    map_add, map_add, coeff_z_mul_derivative, coeff_derivative]
  positivity

/-- **Equation (2.1).** It multiplies the prediction by n. -/
theorem differentiate_prediction (hd : ∀ i, 1 ≤ d i) :
    differentiate d ((1 + z) ^ n * ∏ i, (1 - z ^ d i)) = (n : ℝ) • ((1 + z) ^ n * ∏ i, (1 - z ^ d i)) := by
  have forms : d⁄dz (∏ i, (1 - z ^ d i)) = -lossSeries d * ∏ i, (1 - z ^ d i) := by
    rw [lossSeries, ← Finset.sum_neg_distrib]
    refine derivative_prod fun i _ => ?_
    rw [map_sub, derivative_one, derivative_pow, derivative_X, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    linear_combination (d i * z ^ (d i - 1)) * one_sub_mul_inv (hd i)
  have squares := mul_derivative_pow (1 + z) n
  rw [map_add, derivative_one, derivative_X] at squares
  rw [differentiate_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul, forms, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  linear_combination (∏ i, (1 - z ^ d i)) * squares

/-! ## The operation on tuples -/

/-- The identity (1 + z) ((1 + z)^n)' = n (1 + z)^n, for the dimensions of the new module. -/
theorem finrank_hat_derived (r e : ℕ) :
    finrank F (hat (derived (free (ModSquares.forms F n) (Fin r))) n e) = 2 ^ n * r * n * n.choose e := by
  rw [finrank_hat]
  cases e with
  | zero => rw [below, finrank_bot]; simp [finrank_polys, finrank_vectors, ModSquares.finrank_forms, mul_assoc]
  | succ e =>
    have pascal := Nat.add_one_mul_choose_eq n (e + 1)
    rw [Nat.choose_succ_succ'] at pascal
    rw [below]
    simp only [finrank_polys, finrank_vectors, ModSquares.finrank_forms, Fintype.card_fin]
    linear_combination 2 ^ n * r * pascal.symm

/-- **Proposition 6.8.** The derivative B of a tuple A satisfies n H_B ≤ (1 + z) (H_A' + G H_A). -/
theorem CommutingTuple.exists_derivative [Infinite F] (hd : ∀ i, 1 ≤ d i)
    (A : CommutingTuple (ModSquares.forms F n) d) :
    ∃ B : CommutingTuple (ModSquares.forms F n) d, (n : ℝ) • B.series ≼ differentiate d A.series := by
  obtain rfl | n_pos := n.eq_zero_or_pos
  · refine ⟨A, ?_⟩
    simpa [differentiate_apply] using
      (A.series_nonneg.derivative.add (nonneg_mul (lossSeries_nonneg hd) A.series_nonneg)).mul_left nonneg_one_add_z
  have size_pos := A.size_pos
  obtain ⟨p, hp⟩ := exists_distinct_points F (Fin n)
  obtain ⟨q, hq⟩ := exists_coprimeFamily F d
  -- Differentiate the free module on which A acts, and make it free again.
  have module := isModuleModSquares_free F n (Fin A.size)
  have newModule := (module.derived hp).hat (module.derived_isSplit p)
  -- On the new module, the maps Aᵢ ⊗ qᵢ are commuting matrices.
  obtain ⟨B, degree, commute, -, smaller⟩ := newModule.exists_matrices (finrank_hat_derived A.size) (by positivity)
    (fun i => ((A.raises i).tensorMap (hq.natDegree i).le).hat) fun i j =>
      Hat.commute_lift_var (commute_tensorMap (commute_act (commute_scalar _ _)) _ _)
  refine ⟨⟨_, by positivity, B, degree, fun i l =>
    commute i l (Hat.commute_lift (commute_tensorMap (commute_act (A.commute i l)) _ _))⟩, ?_⟩
  -- The product rule bounds their cokernel.
  have rule := product_rule A.raises (fun i l => commute_act (A.commute i l)) hq hd
  have bound := (smaller.trans (cokerSeries_hat_le _ d)).trans ((rule.mul_left nonneg_one_add_z).smul (by positivity))
  rw [← differentiate_apply, ← A.size_smul_series, map_smul] at bound
  exact .of_smul (c := 2 ^ n * A.size) (by positivity) (by simpa [smul_smul, CommutingTuple.series] using bound)

theorem derivative_of_tuple : DerivativeOfTuple.{u} := fun _ _ _ _ _ _ hd A => A.exists_derivative hd

/-- **Theorem 6.2.** -/
theorem commuting_tuple_bound : CommutingTupleBound.{u} := by
  intro F _ n m d hd A
  obtain ⟨φ, hφ⟩ := ModSquares.exists_isSpanningHom F (AlgebraicClosure F) n
  refine .trans ?_ (hφ.series_map_le A)
  exact truncation_le_of_averaging (H := CommutingTuple.series)
    (nonneg := CommutingTuple.series_nonneg)
    (start := fun B => by
      rw [B.coeff_zero_series hd]
      simp [fun i => zero_pow (M₀ := ℝ) (Nat.one_le_iff_ne_zero.1 (hd i))])
    (mixing := fun B C => (B.exists_mix_le C).elim fun s hs => ⟨B.mix C s, hs⟩)
    (differentiate_isAveraging hd) n.cast_nonneg (differentiate_prediction hd)
    (imitate := CommutingTuple.exists_derivative hd) (A.map hφ)

end Froberg
