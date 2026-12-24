import PermutedCodes.FunctionField.Divisors

/-!
# Principal divisors have degree zero

A function `x` has at least `[F : K(x)]` poles, because the products of its powers with a basis over `K(x)` have to fit
into Riemann–Roch spaces. It has at most that many zeros. Applying both bounds to `x` and to `x⁻¹` shows that there are
as many zeros as poles (Stichtenoth, Theorem 1.4.11). So a function with more zeros than its poles allow is zero, which
is the one fact about curves that the tests rely on.
-/

noncomputable section

namespace PermutedCodes

open Finset Module
open scoped IntermediateField

theorem linearIndependent_powers {K F : Type} [Field K] [Field F] [Algebra K F] {x : F} (hx : Transcendental K x) :
    LinearIndependent K fun k : ℕ => x ^ k := by
  simpa [Function.comp_def] using (Polynomial.basisMonomials K).linearIndependent.map' (Polynomial.aeval x).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hx))

variable (K : Type) {F : Type} [Field K] [Field F] [Algebra K F]
  [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]

/-- The divisor of zeros and poles of `f`. -/
def principal (f : F) : Divisor K F := .ofSupportFinite (fun P => P.ord f) (finite_ord_ne_zero K f)

/-- The divisor of poles of `f`. -/
def poles (f : F) : Divisor K F := 0 ⊔ -principal K f

variable {K}

@[simp] theorem principal_apply (f : F) (P : Place K F) : principal K f P = P.ord f := rfl

@[simp] theorem poles_apply (f : F) (P : Place K F) : poles K f P = max 0 (-P.ord f) := rfl

@[simp] theorem poles_nonneg (f : F) : 0 ≤ poles K f := le_sup_left

/-- A pole that accounts for the whole degree of a function is its only one. -/
theorem poles_eq_single {P : Place K F} {f : F} (h : deg (poles K f) = poles K f P * P.degree) :
    poles K f = Finsupp.single P (poles K f P) := by
  have effective : 0 ≤ poles K f - Finsupp.single P (poles K f P) := fun Q => by
    by_cases same : P = Q <;> simp [same]
  refine sub_eq_zero.1 (Finsupp.ext fun Q => le_antisymm ?_ (effective Q))
  simpa only [map_sub, deg_single, h, sub_self, Finsupp.zero_apply] using le_deg effective Q

theorem pow_mem_riemannRoch_poles (x : F) {k m : ℕ} (h : k ≤ m) : x ^ k ∈ riemannRoch ((m : ℤ) • poles K x) :=
  mem_riemannRoch.2 fun P => P.mem_of_le_ord <| by
    rw [Finsupp.smul_apply, smul_eq_mul, poles_apply, P.ord_pow, neg_le, ← mul_neg]
    exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by omega)).trans (mul_le_mul_of_nonneg_right (by omega) (by omega))

/-- The products of the first `m` powers of `x` with a basis over `K(x)` are independent. Apart from the poles of those
powers, they have only the poles `C` of the basis. -/
theorem exists_mul_le_finrank {x : F} (hx : Transcendental K x) : ∃ C : Divisor K F, 0 ≤ C ∧
    ∀ m : ℕ, m * finrank K⟮x⟯ F ≤ finrank K (riemannRoch ((m : ℤ) • poles K x + C)) := by
  have := FunctionField.finiteDimensional_of_adjoin_transcendental hx
  let u := finBasis K⟮x⟯ F
  refine ⟨∑ i, poles K (u i), sum_nonneg fun _ _ => poles_nonneg _, fun m => ?_⟩
  have basis (i) : u i ∈ riemannRoch (∑ i, poles K (u i)) :=
    riemannRoch_mono (single_le_sum (fun i _ => poles_nonneg (u i)) (mem_univ i)) <| by
      simpa using pow_mem_riemannRoch_poles (K := K) (u i) (le_refl 1)
  have powers := linearIndependent_powers (x := IntermediateField.AdjoinSimple.gen K x)
    ((transcendental_algebraMap_iff (algebraMap K⟮x⟯ F).injective).1 hx)
  have products := linearIndependent_smul (powers.comp _ (Fin.val_injective (n := m))) u.linearIndependent
  refine le_trans (by simp) ((finrank_span_eq_card products).ge.trans (Submodule.finrank_mono ?_))
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun ⟨k, i⟩ => ?_)
  simpa [IntermediateField.smul_def] using mul_mem_riemannRoch (pow_mem_riemannRoch_poles x k.2.le) (basis i)

private theorem finrank_le_poles {x : F} (hx : Transcendental K x) : finrank K⟮x⟯ F ≤ deg (poles K x) := by
  obtain ⟨P⟩ : Nonempty (Place K F) := inferInstance
  obtain ⟨C, effective, lower⟩ := exists_mul_le_finrank hx
  obtain ⟨m, large⟩ := exists_nat_gt (deg C + P.degree)
  have := (Int.ofNat_le.2 (lower m)).trans <|
    finrank_le_deg_add P _ le_rfl (add_nonneg (zsmul_nonneg (poles_nonneg x) (Int.natCast_nonneg m)) effective)
  rw [map_add, map_zsmul, smul_eq_mul, Nat.cast_mul] at this
  by_contra! lt
  linarith [mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt lt) (Int.natCast_nonneg m)]

private theorem zeros_le_finrank (x : F) : deg (poles K x⁻¹) ≤ finrank K⟮x⟯ F := by
  have zero (P) (hP : P ∈ (poles K x⁻¹).support) : 0 < P.ord x := by simpa using hP
  rw [deg, Finsupp.weight_apply]
  exact (sum_congr rfl fun P hP => by simp [(zero P hP).le]).trans_le (sum_zeros_le_finrank _ zero)

/-- The number of poles of `x` is `[F : K(x)]`. -/
theorem deg_poles_eq_finrank {x : F} (hx : Transcendental K x) : deg (poles K x) = finrank K⟮x⟯ F :=
  (finrank_le_poles hx).antisymm' <| calc
    deg (poles K x) ≤ finrank K⟮x⁻¹⟯ F := by simpa using zeros_le_finrank (K := K) x⁻¹
    _ ≤ deg (poles K x⁻¹) := finrank_le_poles (mt IsAlgebraic.inv_iff.1 hx)
    _ ≤ finrank K⟮x⟯ F := zeros_le_finrank x

theorem poles_eq_zero {x : F} (hx : IsAlgebraic K x) : poles K x = 0 :=
  Finsupp.ext fun P => by simp [not_imp_not.1 P.transcendental hx]

/-- **A function has as many zeros as poles.** -/
theorem deg_principal (f : F) : deg (principal K f) = 0 := by
  have le (x : F) : deg (poles K x⁻¹) ≤ deg (poles K x) := by
    by_cases hx : IsAlgebraic K x
    · rw [poles_eq_zero hx, poles_eq_zero hx.inv]
    · exact (zeros_le_finrank x).trans (finrank_le_poles hx)
  rw [show principal K f = poles K f⁻¹ - poles K f by ext P; simp; omega, map_sub, sub_eq_zero]
  exact (le f).antisymm (by simpa using le f⁻¹)

/-- **A function with too many zeros is zero.** -/
theorem eq_zero_of_deg_neg {G : Divisor K F} {f : F} (hf : f ∈ riemannRoch G) (hG : deg G < 0) : f = 0 := by
  by_contra f0
  have := deg_mono (G := principal K f⁻¹) (H := G) fun P => by
    simpa using neg_le.1 (Place.le_ord (mem_riemannRoch.1 hf P) f0)
  rw [deg_principal] at this
  omega

end PermutedCodes
