import ThreeXors.Pads.TwoPartDecomposition.DescentOnDerivatives
import ThreeXors.Pads.TwoPartDecomposition.MaskFromServedProducts
import ThreeXors.Pads.TwoPartDecomposition.StringsAsPolynomials

/-! # The short exposing map

The map of Lemma 17.7, made with Hasse derivatives. It reads two strings as polynomials, and lists the coefficients of
the products of one with derivatives of the other (`derivativeProducts`). The derivatives in at most 33 (n + 1)
variables suffice to make it exposing, and there are few of them (`maskSt`). -/

open scoped Classical

noncomputable section
namespace Pke.Halving
open MvPolynomial Finset Pke.NormalForm

namespace Mk
variable {σ I J L : Type} [Fintype σ] [DecidableEq σ] [Fintype I] [Fintype J]

/-- The output `a` is the coefficient at `m a` of the polynomial of `t` times the derivative of order `d a` of the
polynomial of `u`. The maps `x` and `y` give the exponents of the bits of `t` and `u`. -/
def derivativeProducts (x : I → σ →₀ ℕ) (y : J → σ →₀ ℕ) (d m : L → σ →₀ ℕ) :
    (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2) where
  toFun t :=
    { toFun := fun u a => lcoeff F2 (m a) (hasse (d a) (toPoly y u) * toPoly x t)
      map_add' := fun u u' => funext fun a => by rw [map_add, map_add, add_mul, map_add]; rfl
      map_smul' := fun c u => funext fun a => by rw [map_smul, map_smul, smul_mul_assoc, map_smul]; rfl }
  map_add' t t' := LinearMap.ext fun u => funext fun a => by
    show lcoeff F2 (m a) (_ * toPoly x (t + t')) = lcoeff F2 (m a) _ + lcoeff F2 (m a) _
    rw [map_add, mul_add, map_add]
  map_smul' c t := LinearMap.ext fun u => funext fun a => by
    show lcoeff F2 (m a) (_ * toPoly x (c • t)) = c • lcoeff F2 (m a) _
    rw [map_smul, mul_smul_comm, map_smul]

/-- The product has degree below `ν' + ν` in each variable, so the coefficients in that cube determine it. -/
theorem hasse_mul_eq_sum_cube {ν ν' : ℕ} {x : I → σ →₀ ℕ} {y : J → σ →₀ ℕ} (hx : ∀ p j, x p j < ν)
    (hy : ∀ p j, y p j < ν') (i : σ →₀ ℕ) (t : I → F2) (u : J → F2) : hasse i (toPoly y u) * toPoly x t =
      ∑ m ∈ cube σ (ν' + ν), monomial m ((hasse i (toPoly y u) * toPoly x t).coeff m) := by
  refine (as_sum _).trans (sum_subset (fun m hm => ?_) fun m _ hm => by rw [notMem_support_iff.1 hm, map_zero])
  by_contra hm'
  refine mem_support_iff.1 hm ?_
  simp only [toPoly_apply, map_sum, hasse_monomial, sum_mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ite_eq_right fun h => hm' (mem_cube.2 fun j => ?_)
  have h₁ := hx q j
  have h₂ := hy p j
  rw [← h, Finsupp.add_apply, Finsupp.tsub_apply]
  omega

/-- The map is exposing. The listed products are 0-good, so by induction the products with all derivatives are good.
Every bit of `u` is a fixed combination of the derivatives of its polynomial. -/
theorem isMask_derivativeProducts (St : IsolatesOneProduct) {n ν w : ℕ} (hw : n * Fintype.card σ ≤ 2 ^ w)
    {x : I → σ →₀ ℕ} {y : J → σ →₀ ℕ} (hx : x.Injective) (hy : y.Injective) (hxlt : ∀ p j, x p j < ν)
    (hylt : ∀ p j, y p j < 2 ^ n) :
    IsMask ((2 * 2 ^ n + 1) ^ (66 * (n + 1) * w) + 1)
      (derivativeProducts x y (fun a : Sparse σ (2 ^ n) (33 * (n + 1)) × (σ → Fin (2 ^ n + ν)) => toExp a.1.1)
         fun a => toExp a.2) := by
  classical
  generalize hB' : derivativeProducts x y
    (fun a : Sparse σ (2 ^ n) (33 * (n + 1)) × (σ → Fin (2 ^ n + ν)) => toExp a.1.1) (fun a => toExp a.2) = B
  have hB (t u a) : B t u a = (hasse (toExp a.1.1) (toPoly y u) * toPoly x t).coeff (toExp a.2) := by
    rw [← hB']; rfl
  choose ρ hρ using exists_extract hy hylt
  -- The products with derivatives in few variables are listed by the map, so they are 0-good.
  have hbase : ∀ i : σ →₀ ℕ, (#i.support ≤ 33 * (n + 1) ∨ ¬∀ j, i j < 2 ^ n) →
      Served (fun t u => B t u) 0 fun t u => hasse i (toPoly y u) * toPoly x t := fun i hi => by
    by_cases hi' : i ∈ cube σ (2 ^ n)
    swap
    · simpa only [hasse_toPoly_eq_zero hylt _ hi', zero_mul] using Served.zero 0
    replace hi := hi.resolve_right fun h => h (mem_cube.1 hi')
    obtain ⟨i, -, rfl⟩ := mem_map.1 hi'
    rw [card_support_toExp] at hi
    refine Served.of_eq (fun w => ∑ m, MvPolynomial.monomial (toExp m) (w (⟨i, hi⟩, m))) fun t u w => ?_
    simp only [Pi.add_apply, map_add, sum_add_distrib, hB]
    rw [← sum_map univ toExp fun m => MvPolynomial.monomial m ((hasse _ (toPoly y u) * toPoly x t).coeff m), ← cube,
      ← hasse_mul_eq_sum_cube hxlt hylt, add_add_cancel_right]
  refine IsMask.of_served fun ℓ p => ?_
  -- By induction, the products with all derivatives are good.
  have hall : ∀ i ∈ cube σ (2 ^ n), Served (fun t u => B t u) ((2 * 2 ^ n + 1) ^ (66 * (n + 1) * w))
      fun t u => hasse i (toPoly y u) * toPoly x t := fun i hi =>
    served_hasse_of_sizeSum_le St (toPoly y) ρ hρ (toPoly x) hbase w i ((sizeSum_le (mem_cube.1 hi)).trans
      (((Nat.mul_le_mul_right _ (card_le_univ _)).trans_eq (mul_comm ..)).trans hw))
  -- The bit u p is a combination of these derivatives, and ℓ t is a linear function of the polynomial of t.
  convert (Served.sum _ fun i hi =>
    (hall i hi).map (LinearMap.mulLeft F2 (hasse (y p) (MvPolynomial.monomial i 1)))).map
    (ℓ ∘ₗ LinearMap.pi fun q => lcoeff F2 (x q)) using 3 with t u
  simp only [LinearMap.mulLeft_apply, ← mul_assoc]
  rw [← sum_mul, ← C_coeff_eq_sum_hasse _ _ _ fun i hi => hasse_toPoly_eq_zero hylt u hi, coeff_toPoly hy,
    C_mul', map_smul, smul_eq_mul, mul_comm]
  exact congrArg (fun v => u p * ℓ v) (funext fun q => (coeff_toPoly hx t q).symm)

/-- A power of two that bounds the degree reached by the induction. -/
theorem exposing_degree_le (n w : ℕ) :
    (2 * 2 ^ n + 1) ^ (66 * (n + 1) * w) + 1 ≤ 2 ^ (133 * (n + 1) ^ 2 * (w + 1)) := by
  have a : 2 * 2 ^ n + 1 ≤ 2 ^ (n + 2) := by
    have := Nat.two_pow_pos n
    rw [pow_add]
    omega
  refine (Nat.pow_le_pow_left a _).trans_lt ?_
  rw [← pow_mul]
  refine Nat.pow_lt_pow_right one_lt_two ?_
  have b : (n + 2) * (66 * (n + 1) * w) ≤ 2 * (n + 1) * (66 * (n + 1) * w) := Nat.mul_le_mul_right _ (by omega)
  have c : 2 * (n + 1) * (66 * (n + 1) * w) = 132 * ((n + 1) ^ 2 * w) := by ring
  have d : 133 * (n + 1) ^ 2 * (w + 1) = 133 * ((n + 1) ^ 2 * w) + 133 * (n + 1) ^ 2 := by ring
  have e : 0 < (n + 1) ^ 2 := Nat.pow_pos n.succ_pos
  omega

end Mk

/-- List the products with all derivatives in at most `33 (n + 1)` variables, and count their coefficients. -/
theorem maskSt (St : IsolatesOneProduct) : ExposingMapsOnCubes := fun n ν k w hw => by
  refine ⟨_, inferInstance, _,
    (Mk.isMask_derivativeProducts (σ := Fin k) (ν := ν) (x := toExp (ν := ν)) (y := toExp (ν := 2 ^ n)) St
      (by rwa [Fintype.card_fin]) toExp.injective toExp.injective (fun p j => (p j).2) fun p j => (p j).2).mono
      (Mk.exposing_degree_le n w), ?_⟩
  have := card_sparse_le (σ := Fin k) (2 ^ n) (33 * (n + 1))
  rw [Fintype.card_fin] at this
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ this

end Pke.Halving
