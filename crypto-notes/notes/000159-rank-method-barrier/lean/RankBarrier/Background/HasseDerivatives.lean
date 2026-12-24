import RankBarrier.Background.RationalFunctions
import Shared.Algebra.MvPolynomial.Dimension

/-!
# Hasse derivatives of rational functions (Appendix A.1)

The Hasse derivative `∂^α c` is the coefficient of `ξ^α` in `c(z + ξ)`. Besides the Leibniz rule we need the rule for
composing two derivatives, and the expansion along a line. Both are proved in the same way: by induction on the order, the
difference of the two sides commutes with every variable `z i`, and such an operator is determined by its value at `1`.
-/

noncomputable section

namespace RankBarrier

open Finset MvPowerSeries
open Finsupp (single)
open MvPolynomial (monomialsOfDegree mem_monomialsOfDegree)

variable {F : Type} [Field F] {h : ℕ}

local notation "K" => RationalFn F h

/-! ## The definition and the Leibniz rule -/

private theorem exists_taylorSeries :
    ∃ T : K →+* MvPowerSeries (Fin h) K, (∀ a : F, T (algebraMap F K a) = C (algebraMap F K a)) ∧
      (∀ i, T (genericPoint i) = C (genericPoint i) + X i) ∧ ∀ c, constantCoeff (T c) = c :=
  exists_expansion _ fun i => by
    rw [map_add, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, X_def,
      coeff_monomial_ne (Finsupp.single_ne_zero.2 one_ne_zero).symm, add_zero]

/-- The power series `c(z + ξ)` in `ξ`. -/
def taylorSeries : K →+* MvPowerSeries (Fin h) K := exists_taylorSeries.choose

/-- The Hasse derivative `∂^α`. -/
def hasse (α : Fin h →₀ ℕ) : K →ₗ[F] K where
  toFun c := coeff α (taylorSeries c)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' a c := by
    rw [Algebra.smul_def, map_mul, taylorSeries, exists_taylorSeries.choose_spec.1, coeff_C_mul]
    exact (Algebra.smul_def a _).symm

theorem hasse_apply (α : Fin h →₀ ℕ) (c : K) : hasse α c = coeff α (taylorSeries c) := rfl

@[simp] theorem hasse_zero (c : K) : hasse 0 c = c := exists_taylorSeries.choose_spec.2.2 c

theorem hasse_one (α : Fin h →₀ ℕ) : hasse α (1 : K) = if α = 0 then 1 else 0 := by
  rw [hasse_apply, map_one, coeff_one]

/-- **The Leibniz rule.** -/
theorem hasse_mul (α : Fin h →₀ ℕ) (c c' : K) : hasse α (c * c') = ∑ x ∈ antidiagonal α, hasse x.1 c * hasse x.2 c' := by
  simp only [hasse_apply, map_mul, coeff_mul]

private theorem hasse_genericPoint_mul (α : Fin h →₀ ℕ) (i : Fin h) (c : K) : hasse α (genericPoint i * c) =
    genericPoint i * hasse α c + coeff α (taylorSeries c * monomial (single i 1) 1) := by
  have : taylorSeries (genericPoint i : K) = _ := exists_taylorSeries.choose_spec.2.1 i
  rw [hasse_apply, map_mul, this, add_mul, map_add, coeff_C_mul, mul_comm (X i), X_def, hasse_apply]

private theorem hasse_genericPoint_mul_of_eq_zero {α : Fin h →₀ ℕ} {i : Fin h} (hα : α i = 0) (c : K) :
    hasse α (genericPoint i * c) = genericPoint i * hasse α c := by
  rw [hasse_genericPoint_mul, coeff_mul, sum_eq_zero, add_zero]
  intro x hx
  rw [coeff_monomial_ne, mul_zero]
  intro e
  simp [← HasAntidiagonal.mem_antidiagonal.1 hx, e] at hα

private theorem hasse_succ_genericPoint_mul (α : Fin h →₀ ℕ) (i : Fin h) (c : K) :
    hasse (α + single i 1) (genericPoint i * c) = genericPoint i * hasse (α + single i 1) c + hasse α c := by
  rw [hasse_genericPoint_mul, coeff_add_mul_monomial, mul_one, ← hasse_apply]

private theorem exponent_cases (α : Fin h →₀ ℕ) (i : Fin h) : α i = 0 ∨ ∃ α', α = α' + single i 1 :=
  or_iff_not_imp_left.2 fun hα =>
    ⟨α - single i 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hα))).symm⟩

private theorem sum_add_single (α : Fin h →₀ ℕ) (i : Fin h) : ∑ j, (α + single i 1 : Fin h →₀ ℕ) j = ∑ j, α j + 1 := by
  simp [sum_add_distrib, Finsupp.single_apply]

/-! ## Composition -/

/-- The binomial coefficient `(α + β choose α)` of two exponent vectors. -/
def multiChoose (α β : Fin h →₀ ℕ) : ℕ := ∏ i, (α i + β i).choose (α i)

private theorem multiChoose_add_single (α β : Fin h →₀ ℕ) (i : Fin h) : ∃ rest : ℕ, ∀ a b,
    multiChoose (α + single i a) (β + single i b) = (α i + β i + (a + b)).choose (α i + a) * rest := by
  refine ⟨∏ j ∈ univ.erase i, (α j + β j).choose (α j), fun a b => ?_⟩
  rw [multiChoose, ← mul_prod_erase _ _ (mem_univ i)]
  exact congrArg₂ _ (by simp [add_add_add_comm]) (prod_congr rfl fun j hj => by simp [(ne_of_mem_erase hj).symm])

private theorem multiChoose_succ_left (α : Fin h →₀ ℕ) {β : Fin h →₀ ℕ} {i : Fin h} (hβ : β i = 0) :
    multiChoose (α + single i 1) β = multiChoose α β := by
  obtain ⟨rest, e⟩ := multiChoose_add_single α β i
  exact (by simpa [hβ] using e 1 0 : _ = rest).trans (by simpa [hβ] using (e 0 0).symm)

private theorem multiChoose_succ_succ (α β : Fin h →₀ ℕ) (i : Fin h) : multiChoose (α + single i 1) (β + single i 1) =
    multiChoose α (β + single i 1) + multiChoose (α + single i 1) β := by
  obtain ⟨rest, e⟩ := multiChoose_add_single α β i
  have left := e 0 1
  have right := e 1 0
  simp only [Finsupp.single_zero, add_zero, zero_add] at left right
  rw [e, left, right, ← add_mul, ← add_assoc, Nat.choose_succ_succ]

theorem multiChoose_comm (α β : Fin h →₀ ℕ) : multiChoose α β = multiChoose β α :=
  prod_congr rfl fun i _ => by rw [Nat.choose_symm_add, add_comm]

/-- **The rule for composition:** `∂^α ∂^β = (α + β choose α) ∂^(α + β)`. -/
theorem hasse_hasse (α β : Fin h →₀ ℕ) (c : K) : hasse α (hasse β c) = multiChoose α β * hasse (α + β) c := by
  induction hn : ∑ j, α j + ∑ j, β j using Nat.strong_induction_on generalizing α β c with | _ n ih => ?_
  subst hn
  have key := eq_mul_of_commute_genericPoint (hasse α ∘ₗ hasse β - multiChoose α β • hasse (α + β) : K →ₗ[F] K)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at key
  simp only [nsmul_eq_mul] at key
  have at_one : hasse α (hasse β (1 : K)) = multiChoose α β * hasse (α + β) (1 : K) := by
    by_cases hβ : β = 0 <;> simp [hasse_one, hβ, multiChoose]
  refine sub_eq_zero.1 ((key (fun i c => ?_) c).trans (by rw [at_one, sub_self, mul_zero]))
  -- The commutator with `z i` vanishes by Pascal's rule.
  rcases exponent_cases α i with hα | ⟨α, rfl⟩ <;> rcases exponent_cases β i with hβ | ⟨β, rfl⟩
  · rw [hasse_genericPoint_mul_of_eq_zero hβ, hasse_genericPoint_mul_of_eq_zero hα,
      hasse_genericPoint_mul_of_eq_zero (by simp [hα, hβ])]
    ring
  · rw [← add_assoc, hasse_succ_genericPoint_mul, hasse_succ_genericPoint_mul, map_add,
      hasse_genericPoint_mul_of_eq_zero hα, ih _ (by rw [sum_add_single]; omega) α β c rfl,
      multiChoose_comm α (β + _), multiChoose_succ_left β hα, multiChoose_comm]
    ring
  · rw [add_right_comm, hasse_genericPoint_mul_of_eq_zero hβ, hasse_succ_genericPoint_mul, hasse_succ_genericPoint_mul,
      ih _ (by rw [sum_add_single]; omega) α β c rfl, multiChoose_succ_left α hβ]
    ring
  · rw [← add_assoc, hasse_succ_genericPoint_mul, hasse_succ_genericPoint_mul, map_add, hasse_succ_genericPoint_mul,
      ih _ (by rw [sum_add_single α]; omega) α (β + single i 1) c rfl,
      ih _ (by rw [sum_add_single β]; omega) (α + single i 1) β c rfl, multiChoose_succ_succ, ← add_assoc α,
      add_right_comm α β, Nat.cast_add]
    ring

/-! ## The expansion along a line -/

private theorem sum_hasse_genericPoint_mul (x : Fin h → K) (k : ℕ) (i : Fin h) (c : K) :
    ∑ α ∈ monomialsOfDegree (Fin h) (k + 1), (∏ j, x j ^ α j) * hasse α (genericPoint i * c) =
      genericPoint i * ∑ α ∈ monomialsOfDegree (Fin h) (k + 1), (∏ j, x j ^ α j) * hasse α c +
        x i * ∑ α ∈ monomialsOfDegree (Fin h) k, (∏ j, x j ^ α j) * hasse α c := by
  rw [← sub_eq_iff_eq_add', mul_sum, mul_sum, ← sum_sub_distrib,
    ← sum_subset (s₁ := (monomialsOfDegree (Fin h) k).image (· + single i 1)), sum_image (by simp [Set.InjOn])]
  · refine sum_congr rfl fun α _ => ?_
    have : ∏ j, x j ^ (α + single i 1 : Fin h →₀ ℕ) j = (∏ j, x j ^ α j) * x i := by
      simp [pow_add, prod_mul_distrib, Finsupp.single_apply, -mul_ite]
    rw [hasse_succ_genericPoint_mul, this]
    ring
  · exact image_subset_iff.2 fun α hα => by rw [mem_monomialsOfDegree, sum_add_single, mem_monomialsOfDegree.1 hα]
  · intro α hα other
    rcases exponent_cases α i with zero | ⟨α, rfl⟩
    · rw [hasse_genericPoint_mul_of_eq_zero zero]
      ring
    · rw [mem_monomialsOfDegree, sum_add_single] at hα
      exact absurd (mem_image_of_mem _ (mem_monomialsOfDegree.2 (by omega))) other

/-- **The expansion along a line:** `c(z + sx) = ∑ s^|α| x^α ∂^α c`. -/
theorem coeff_alongLine (x : Fin h → K) (k : ℕ) (c : K) :
    PowerSeries.coeff k (alongLine x c) = ∑ α ∈ monomialsOfDegree (Fin h) k, (∏ j, x j ^ α j) * hasse α c := by
  induction k generalizing c with
  | zero =>
    have : monomialsOfDegree (Fin h) 0 = {0} := by ext α; simp [Finsupp.ext_iff]
    simp [this]
  | succ k ih =>
    let coefficient : K →ₗ[F] K := ⟨⟨fun c => PowerSeries.coeff (k + 1) (alongLine x c), by simp⟩, fun a c => by
      simp only [Algebra.smul_def, map_mul, alongLine_algebraMap, PowerSeries.coeff_C_mul, RingHom.id_apply]⟩
    have key := eq_mul_of_commute_genericPoint
      (coefficient - ∑ α ∈ monomialsOfDegree (Fin h) (k + 1), (∏ j, x j ^ α j) • hasse α)
    simp only [coefficient, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.coe_mk, AddHom.coe_mk] at key
    refine sub_eq_zero.1 ((key (fun i c => ?_) c).trans ?_)
    · rw [sum_hasse_genericPoint_mul, ← ih, map_mul, alongLine_genericPoint, add_mul, map_add, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      ring
    · rw [sum_eq_zero fun α hα => by rw [hasse_one, ite_eq_right (by rintro rfl; simp at hα), mul_zero]]
      simp

end RankBarrier
