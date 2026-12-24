import SumsOfProducts.Referee.Sections
import Shared.Algebra.MvPolynomial.Derivative

/-!
# Derivatives in characteristic two

The partial derivatives commute and have square zero, so an iterated derivative is given by a set of variables. This
file has the Leibniz rule (7.2), and expresses the sections of a polynomial by its derivatives.
-/

noncomputable section

namespace SumsOfProducts.Referee

open MvPolynomial Finset

variable {q N : ℕ} {i : Fin q} {S T : Finset (Fin q)} {u v : Poly q}

/-- The derivative in each of the variables `T`. -/
def derivs (T : Finset (Fin q)) : Module.End 𝔽₂ (Poly q) :=
  T.noncommProd (fun i => (pderiv i).toLinearMap) fun i _ j _ _ => LinearMap.ext (pderiv_comm i j)

@[simp] theorem derivs_empty : derivs ∅ v = v := rfl

theorem derivs_insert (hi : i ∉ T) : derivs (insert i T) v = pderiv i (derivs T v) :=
  LinearMap.congr_fun (noncommProd_insert_of_notMem T i _ _ hi) v

theorem derivs_pderiv : derivs T (pderiv i v) = pderiv i (derivs T v) := by
  induction T using Finset.induction_on with
  | empty => rfl
  | insert j T hj ih => rw [derivs_insert hj, derivs_insert hj, ih, pderiv_comm]

theorem pderiv_pderiv_self : pderiv i (pderiv i v) = 0 := MvPolynomial.ext _ _ fun s => by
  have consecutive : ∀ c a : 𝔽₂, c * (a + 1 + 1) * (a + 1) = 0 := by decide
  rw [coeff_pderiv, coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_succ, consecutive,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

theorem pderiv_derivs : pderiv i (derivs T v) = if i ∈ T then 0 else derivs (insert i T) v := by
  split_ifs with hi
  · rw [← insert_erase hi, derivs_insert (notMem_erase i T), pderiv_pderiv_self]
  · rw [derivs_insert hi]

theorem derivs_derivs : derivs S (derivs T v) = if Disjoint S T then derivs (S ∪ T) v else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [derivs_insert hi, ih]
    by_cases apart : Disjoint S T <;> by_cases hT : i ∈ T <;> simp [apart, hT, hi, pderiv_derivs]

/-- The Leibniz rule (7.2). -/
theorem derivs_mul (c : Finset (Fin q)) (u v : Poly q) :
    derivs c u * v = ∑ A ∈ c.powerset, derivs A (u * derivs (c \ A) v) := by
  induction c using Finset.induction_on generalizing v with
  | empty => simp
  | insert i c hi ih =>
    have leibniz : pderiv i (derivs c u) * v = derivs c u * pderiv i v + pderiv i (derivs c u * v) := by
      rw [pderiv_mul, add_left_comm, ZModModule.add_self, add_zero]
    rw [derivs_insert hi, leibniz, ih, ih, map_sum, sum_powerset_insert hi]
    refine congrArg₂ (· + ·) (sum_congr rfl fun A hA => ?_) (sum_congr rfl fun A hA => ?_)
    all_goals have out : i ∉ A := notMem_of_mem_powerset_of_notMem hA hi
    · rw [insert_sdiff_of_notMem _ out, derivs_insert (by simp [hi]), derivs_pderiv]
    · rw [derivs_insert out, insert_sdiff_insert, sdiff_insert_of_notMem hi]

theorem derivs_mem_box (T : Finset (Fin q)) (hv : v ∈ box q N) : derivs T v ∈ box q N := by
  induction T using Finset.induction_on with
  | empty => exact hv
  | insert i T hi ih =>
    refine mem_box.2 fun s j large => ?_
    rw [derivs_insert hi, coeff_pderiv, mem_box.1 ih _ j (by rw [Finsupp.add_apply]; omega), zero_mul]

/-- The operator `Y i * ∂ i + c` keeps the monomials whose exponent of `Y i` has a prescribed parity. Applying one such
operator for each variable leaves the part of a polynomial that belongs to one section. -/
theorem exists_projection (a : Fin q → Fin 2) {P : (Poly q → Poly q) → Prop} (start : P id)
    (step : ∀ L i (c : 𝔽₂), P L → P fun v => X i * pderiv i (L v) + c • L v) :
    P fun v => cartier a v ^ 2 * monomial (exponents a) 1 := by
  have partly (T : Finset (Fin q)) : ∃ L : Poly q →ₗ[𝔽₂] Poly q, P L ∧
      ∀ s c, L (monomial s c) = (∏ i ∈ T, ((s i : 𝔽₂) + ((a i : ℕ) + 1))) • monomial s c := by
    induction T using Finset.induction_on with
    | empty => exact ⟨LinearMap.id, start, by simp⟩
    | insert i T hi ih =>
      obtain ⟨L, holds, value⟩ := ih
      refine ⟨LinearMap.mulLeft 𝔽₂ (X i) ∘ₗ (pderiv i).toLinearMap ∘ₗ L + (((a i : ℕ) : 𝔽₂) + 1) • L,
        step L i _ holds, fun s c => ?_⟩
      show X i * pderiv i (L (monomial s c)) + (((a i : ℕ) : 𝔽₂) + 1) • L (monomial s c) = _
      rw [value, prod_insert hi, mul_smul, smul_monomial, X_mul_pderiv_monomial, add_smul (s i : 𝔽₂),
        Nat.cast_smul_eq_nsmul]
  obtain ⟨L, holds, value⟩ := partly univ
  suffices ∀ v, L v = cartier a v ^ 2 * monomial (exponents a) 1 from funext this ▸ holds
  intro v
  induction v using MvPolynomial.induction_on' with
  | add u v hu hv => rw [map_add, map_add, hu, hv, CharTwo.add_sq, add_mul]
  | monomial s c =>
    obtain ⟨t, a', rfl⟩ := exists_last_digits s
    have square : monomial (2 • t + exponents a') c = monomial t c ^ 2 * monomial (exponents a') 1 := by
      rw [monomial_pow, monomial_mul_monomial, mul_one, sq, bit_mul_self]
    have parity (i) : (((2 • t + exponents a') i : ℕ) : 𝔽₂) + ((a i : ℕ) + 1) = if a' i = a i then 1 else 0 := by
      have test : ∀ (z : 𝔽₂) (d d' : Fin 2), (2 : ℕ) * z + (d : ℕ) + ((d' : ℕ) + 1) = if d = d' then 1 else 0 := by
        decide
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, exponents_apply, Nat.cast_add, Nat.cast_mul, test]
    rw [value, prod_congr rfl fun i _ => parity i, square, cartier_pow_mul_monomial (pow_one 2).symm]
    simp only [Fintype.prod_boole, ← _root_.funext_iff]
    split_ifs with same <;> simp [same]

end SumsOfProducts.Referee
