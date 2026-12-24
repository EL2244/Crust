import RandomizedEncodings.Sums.Middle
import Shared.Algebra.MvPolynomial.Multiplicity
import Shared.Algebra.Primes.Lucas

/-! # The high and the low digits of the exponents (the identities of Lemma 10.2)

Let `b` be a power of two, and write exponents in base `b`. The middle coefficient of `H` for `b²` is the middle
coefficient for `b` of a polynomial `highDigits b H` of much lower degree. By Lucas's theorem, each value of that
polynomial is in turn the middle coefficient for `b` of a Hasse derivative of `H`, whose values are short sums of values
of `H`. -/

noncomputable section

namespace RandomizedEncodings.Sums

open Finset MvPolynomial

variable {K : Type} [Field K] {m b k L : ℕ} {H : MvPolynomial (Fin m) K}

/-- Keep the monomials in which every exponent has the low digit `b - 1`, and drop that digit. -/
def highDigits (b : ℕ) (H : MvPolynomial (Fin m) K) : MvPolynomial (Fin m) K :=
  ∑ e ∈ H.support with ∀ i, e i % b = b - 1, monomial (Finsupp.equivFunOnFinite.symm fun i => e i / b) (H.coeff e)

/-- The Hasse derivative of `H` in the direction `w` that has degree `m (b - 1)`. -/
def derivative (b : ℕ) (w : Fin m → K) : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K :=
  homogeneousComponent (m * (b - 1)) ∘ₗ (taylor w).toLinearMap

theorem isLinearMap_highDigits (b : ℕ) : IsLinearMap K (highDigits (K := K) (m := m) b) := by
  let L := (basisMonomials (Fin m) K).constr K fun e =>
    if ∀ i, e i % b = b - 1 then monomial (Finsupp.equivFunOnFinite.symm fun i => e i / b) (1 : K) else 0
  suffices highDigits b = ⇑L from this ▸ L.isLinear
  funext H
  simp only [L, highDigits, sum_filter, Module.Basis.constr_apply, smul_ite, smul_zero, smul_monomial, smul_eq_mul,
    mul_one]
  rfl

theorem two_digits (hb : 1 ≤ b) : b * b - 1 = b * (b - 1) + (b - 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp [Nat.mul_succ]

theorem isHomogeneous_highDigits (hb : 1 ≤ b) (hH : H.IsHomogeneous (m * (b * b - 1))) :
    (highDigits b H).IsHomogeneous (m * (b - 1)) := by
  refine IsHomogeneous.sum _ _ _ fun e he => isHomogeneous_monomial _ ?_
  obtain ⟨he, low⟩ := mem_filter.1 he
  have degree := isHomogeneous_iff.1 hH e he
  rw [Finsupp.sum_id_eq_sum, sum_congr rfl fun i _ => (Nat.div_add_mod (e i) b).symm, two_digits hb] at degree
  simp only [low, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at degree
  rw [Finsupp.degree_eq_sum, Finsupp.coe_equivFunOnFinite_symm]
  exact Nat.eq_of_mul_eq_mul_left hb (by linarith)

theorem middle_highDigits (hb : 1 ≤ b) (H : MvPolynomial (Fin m) K) : middle b (highDigits b H) = middle (b * b) H := by
  have digits (e : ℕ) : e % b = b - 1 ∧ e / b = b - 1 ↔ e = b * b - 1 := by
    rw [and_comm, Nat.div_mod_unique hb, two_digits hb]
    omega
  conv_rhs => rw [as_sum H]
  rw [middle, middle, highDigits, coeff_sum, coeff_sum, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  rw [coeff_monomial, coeff_monomial, ← ite_and]
  refine if_congr ?_ rfl rfl
  simp only [DFunLike.ext_iff, Finsupp.coe_equivFunOnFinite_symm, ← forall_and, digits]

/-- By Lucas's theorem, `e.choose (2 ^ k - 1)` is odd exactly if the last `k` bits of `e` are ones. -/
theorem cast_choose [CharP K 2] (e k : ℕ) :
    (e.choose (2 ^ k - 1) : K) = if e % 2 ^ k = 2 ^ k - 1 then 1 else 0 := by
  have low := Nat.mod_lt e (Nat.two_pow_pos k)
  rw [CharP.natCast_eq_natCast' K 2 (Choose.choose_modEq_choose_mod_pow (p := 2) (a := k) (by omega))]
  split_ifs with h
  · rw [h, Nat.choose_self, Nat.cast_one]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

theorem middle_derivative [CharP K 2] (w : Fin m → K) (H : MvPolynomial (Fin m) K) :
    middle (2 ^ k) (derivative (2 ^ k) w H) = eval (fun i => w i ^ 2 ^ k) (highDigits (2 ^ k) H) := by
  rw [derivative, LinearMap.comp_apply, middle_homogeneousComponent, middle, AlgHom.toLinearMap_apply, coeff_taylor,
    highDigits, map_sum, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  simp only [Polynomial.coeff_X_add_C_pow, eval_monomial, Finsupp.prod_pow, Finsupp.coe_equivFunOnFinite_symm,
    cast_choose]
  split_ifs with low
  · refine congrArg _ (prod_congr rfl fun i _ => ?_)
    have := Nat.div_add_mod (e i) (2 ^ k)
    rw [ite_eq_left (low i), mul_one, ← pow_mul, ← low i]
    congr 1
    omega
  · obtain ⟨i, hi⟩ := not_forall.1 low
    rw [prod_eq_zero (mem_univ i) (by rw [ite_eq_right hi, mul_zero]), mul_zero]

/-- A value of a derivative is a combination of values on a line. -/
theorem pointSumOn_derivative [Fintype K] {T : ℕ} (hT : T ≤ Fintype.card K) (b : ℕ) (w x : Fin m → K) :
    PointSumOn (·.totalDegree < T) T fun H => eval x (derivative b w H) := by
  obtain ⟨s, c, hs, h⟩ := exists_homogeneousComponent_eq_sum (m := m) hT (m * (b - 1))
  exact ⟨_, ⟨K, s, c, (· • x + w), hs, fun _ => rfl⟩, fun H hH =>
    (h (taylor w H) (by simpa using hH) x).trans (by simp)⟩

/-- A short sum of values of `highDigits b H` is the middle coefficient for `b` of a polynomial `low H`, whose values
are short sums of values of `H`. -/
theorem exists_low_digits [Fintype K] [CharP K 2] {T : ℕ} (hT : T ≤ Fintype.card K) (k : ℕ)
    {φ : MvPolynomial (Fin m) K → K} (hφ : IsPointSum L φ) :
    ∃ low : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K, (∀ H, (low H).IsHomogeneous (m * (2 ^ k - 1))) ∧
      (∀ H, middle (2 ^ k) (low H) = φ (highDigits (2 ^ k) H)) ∧
      ∀ x, PointSumOn (·.totalDegree < T) (L * T) fun H => eval x (low H) := by
  obtain ⟨P, s, c, x, hs, hφ⟩ := hφ
  choose w hw using fun i j => (bijective_iterateFrobenius K 2 k).surjective (x i j)
  refine ⟨∑ i ∈ s, c i • derivative (2 ^ k) (w i), ?_⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_C_mul]
  refine ⟨fun H => ?_, fun H => ?_, fun x' => ?_⟩
  · exact IsHomogeneous.sum _ _ _ fun i _ => (homogeneousComponent_isHomogeneous _ _).C_mul _
  · rw [hφ, middle, coeff_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_C_mul, ← middle, middle_derivative]
    simp only [← iterateFrobenius_def, hw]
  · exact (PointSumOn.sum hs c fun i => pointSumOn_derivative hT (2 ^ k) (w i) x').congr fun H => by simp

end RandomizedEncodings.Sums
