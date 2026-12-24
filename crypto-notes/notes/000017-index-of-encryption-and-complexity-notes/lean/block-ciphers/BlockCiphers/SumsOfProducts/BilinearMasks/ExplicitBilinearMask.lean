import BlockCiphers.SumsOfProducts.BilinearMasks.DescentOnDerivatives
import ThreeXors.Pads.TwoPartDecomposition.MaskFromServedProducts
import ThreeXors.Pads.TwoPartDecomposition.StringsAsPolynomials

/-! The strings `t` and `u` are read as polynomials in several variables. The bilinear map given by `maskCoeff`
lists the coefficients of the products `∂^i u · t`, for the Hasse derivatives whose order `i` has few nonzero
coordinates. It is a mask, with explicit parameters (`isMask_maskCoeff`). -/

open scoped Classical

section
noncomputable section

namespace Pke.NormalForm

open MvPolynomial Finset

variable {σ I J : Type} [Fintype σ] [DecidableEq σ]

variable [Fintype I] [Fintype J]

theorem hasse_mul_eq_sum {ν : ℕ} {x : I → σ →₀ ℕ} {y : J → σ →₀ ℕ} (hx : ∀ p j, x p j < ν) (hy : ∀ p j, y p j < ν)
    (i : σ →₀ ℕ) (t : I → F2) (u : J → F2) : hasse i (toPoly y u) * toPoly x t =
      ∑ m ∈ cube σ (2 * ν), monomial m ((hasse i (toPoly y u) * toPoly x t).coeff m) := by
  refine (as_sum _).trans (sum_subset (fun m hm => ?_) fun m _ hm => by rw [notMem_support_iff.1 hm, map_zero])
  by_contra hm'
  refine mem_support_iff.1 hm ?_
  simp only [toPoly_apply, map_sum, hasse_monomial, sum_mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ite_eq_right fun h => hm' (mem_cube.2 fun j => ?_)
  have h₁ := hx q j
  have h₂ := hy p j
  rw [← h, Finsupp.add_apply, Finsupp.tsub_apply]
  omega

end Pke.NormalForm
end
end

noncomputable section

namespace Pke.NormalForm

open MvPolynomial Finset

section
variable {σ I J : Type} [Fintype σ] [DecidableEq σ] [Fintype I] [Fintype J] {ν : ℕ}

/-- Let the bits `t q` and `u p` be the coefficients of `Y ^ x q` and `Y ^ y p`. This is the coefficient of
`t q * u p` within the coefficient of `Y ^ m` in `∂ ^ i u * t`. -/
def maskCoeff (x : I → σ → Fin ν) (y : J → σ → Fin ν) (i : σ → Fin ν) (m : σ → Fin (2 * ν)) (q : I) (p : J) : F2 :=
  if ∀ j, (y p j + x q j : ℕ) = m j + i j then ∏ j, ((y p j : ℕ).choose (i j) : F2) else 0

theorem coeff_hasse_mul (x : I → σ → Fin ν) (y : J → σ → Fin ν) (i : σ → Fin ν) (m : σ → Fin (2 * ν)) (t : I → F2)
    (u : J → F2) : (hasse (toExp i) (toPoly (toExp ∘ y) u) * toPoly (toExp ∘ x) t).coeff (toExp m) =
      ∑ q, ∑ p, t q * (u p * maskCoeff x y i m q p) := by
  simp only [toPoly_apply, map_sum, hasse_monomial, sum_mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  by_cases le : ∀ j, (i j : ℕ) ≤ y p j
  · have iff : toExp (y p) - toExp i + toExp (x q) = toExp m ↔ ∀ j, (y p j + x q j : ℕ) = m j + i j := by
      refine Finsupp.ext_iff.trans (forall_congr' fun j => ?_)
      have := le j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, toExp_apply]
      omega
    simp [maskCoeff, iff, mchoose, mul_comm]
  · obtain ⟨j, hj⟩ := not_forall.1 le
    have zero : ∏ j, ((y p j : ℕ).choose (i j) : F2) = 0 :=
      prod_eq_zero (mem_univ j) (by rw [Nat.choose_eq_zero_of_lt (not_le.1 hj), Nat.cast_zero])
    simp [maskCoeff, mchoose, zero]
end

/-- The explicit mask for `ν = 2 ^ n` and block size `o`, valid for all embeddings of the bit positions
into the cube. -/
theorem isMask_maskCoeff {n o k : ℕ} (ho : 1 ≤ o) {I J : Type} [Fintype I] [Fintype J]
    {x : I → Fin k → Fin (2 ^ n)} {y : J → Fin k → Fin (2 ^ n)} (hx : x.Injective) (hy : y.Injective) :
    IsMask ((2 * 2 ^ n + 1) ^ (n * k / o + 1) + 1) (bilinOf fun q p
      (a : Sparse (Fin k) (2 ^ n) ((2 * 2 ^ n - 2) * o * 2 * o) × (Fin k → Fin (2 * 2 ^ n))) =>
        maskCoeff x y a.1.1 a.2 q p) := by
  classical
  set c := (2 * 2 ^ n - 2) * o * 2 * o
  set B := bilinOf fun q p (a : Sparse (Fin k) (2 ^ n) c × (Fin k → Fin (2 * 2 ^ n))) => maskCoeff x y a.1.1 a.2 q p
  have hB (t u a) : B t u a = (hasse (toExp a.1.1) (toPoly (toExp ∘ y) u) * toPoly (toExp ∘ x) t).coeff (toExp a.2) :=
    (congrFun (bilinOf_apply ..) a).trans (coeff_hasse_mul ..).symm
  have hxlt (p j) : (toExp ∘ x) p j < 2 ^ n := (x p j).2
  have hylt (p j) : (toExp ∘ y) p j < 2 ^ n := (y p j).2
  replace hx := toExp.injective.comp hx
  replace hy := toExp.injective.comp hy
  generalize toExp ∘ x = x at *
  generalize toExp ∘ y = y at *
  choose ρ hρ using exists_extract hy hylt
  have hbase : ∀ i : Fin k →₀ ℕ, i.support.card ≤ c →
      Served (fun t u => B t u) 0 fun t u => hasse i (toPoly y u) * toPoly x t := fun i hi => by
    by_cases hi' : i ∈ cube (Fin k) (2 ^ n)
    swap
    · simpa only [hasse_toPoly_eq_zero hylt _ hi', zero_mul] using Served.zero 0
    obtain ⟨i, -, rfl⟩ := mem_map.1 hi'
    rw [card_support_toExp] at hi
    refine Served.of_eq (fun w => ∑ m, MvPolynomial.monomial (toExp m) (w (⟨i, hi⟩, m))) fun t u w => ?_
    simp only [Pi.add_apply, map_add, sum_add_distrib, hB]
    rw [← sum_map univ toExp fun m => MvPolynomial.monomial m ((hasse _ (toPoly y u) * toPoly x t).coeff m), ← cube,
      ← hasse_mul_eq_sum hxlt hylt, add_add_cancel_right]
  refine IsMask.of_served fun ℓ p => ?_
  have hall : ∀ i ∈ cube (Fin k) (2 ^ n), Served (fun t u => B t u) ((2 * 2 ^ n + 1) ^ (n * k / o + 1))
      fun t u => hasse i (toPoly y u) * toPoly x t := fun i hi => by
    refine served_descent (toPoly y) ρ hρ (toPoly x) hbase _ i (le_trans (b := n * k) ?_ ?_)
    · refine (sum_le_card_nsmul _ _ n fun j _ => Nat.size_le.2 (mem_cube.1 hi j)).trans ?_
      simp [mul_comm]
    · rw [add_mul, one_mul]
      exact (Nat.lt_div_mul_add ho).le
  convert (Served.sum _ fun i hi =>
    (hall i hi).map (LinearMap.mulLeft F2 (hasse (y p) (MvPolynomial.monomial i 1)))).map
    (ℓ ∘ₗ LinearMap.pi fun q => lcoeff F2 (x q)) using 3 with t u
  simp only [LinearMap.mulLeft_apply, ← mul_assoc]
  rw [← sum_mul, ← C_coeff_eq_sum_hasse _ _ _ fun i hi => hasse_toPoly_eq_zero hylt u hi, coeff_toPoly hy,
    C_mul', map_smul, smul_eq_mul, mul_comm]
  exact congrArg (fun v => u p * ℓ v) (funext fun q => (coeff_toPoly hx t q).symm)

end Pke.NormalForm
