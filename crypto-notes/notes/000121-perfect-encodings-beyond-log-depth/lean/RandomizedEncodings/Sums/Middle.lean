import RandomizedEncodings.Sums.Functionals
import Shared.Algebra.MvPolynomial.Homogeneous
import Shared.Algebra.Polynomial.Lagrange

/-! # Functionals as middle coefficients (Lemma 10.1)

Any linear functional of a polynomial `g` is the middle coefficient of `τ g`, for a fixed polynomial `τ`. That
coefficient lies in one homogeneous part of `τ g`, and a value of this part is a short sum of values of `τ g`, on a line
through the origin. -/

noncomputable section

namespace RandomizedEncodings.Sums

open Finset MvPolynomial

variable {K : Type} [Field K] {m b L L' : ℕ} {φ φ' : MvPolynomial (Fin m) K → K} {𝒢 : MvPolynomial (Fin m) K → Prop}

/-- On the polynomials in `𝒢`, `φ` is an `L`-point functional. -/
def PointSumOn (𝒢 : MvPolynomial (Fin m) K → Prop) (L : ℕ) (φ : MvPolynomial (Fin m) K → K) : Prop :=
  ∃ φ', IsPointSum L φ' ∧ ∀ H, 𝒢 H → φ H = φ' H

theorem isPointSum_of_le (h : IsPointSum L φ) (hL : L ≤ L') : IsPointSum L' φ :=
  let ⟨P, s, c, x, hs, h⟩ := h
  ⟨P, s, c, x, hs.trans hL, h⟩

theorem PointSumOn.congr (h : PointSumOn 𝒢 L φ) (e : ∀ H, φ' H = φ H) : PointSumOn 𝒢 L φ' := (funext e : φ' = φ) ▸ h

theorem PointSumOn.sum {P : Type} {s : Finset P} (hs : #s ≤ L) (c : P → K) {φ : P → MvPolynomial (Fin m) K → K}
    (h : ∀ i, PointSumOn 𝒢 L' (φ i)) : PointSumOn 𝒢 (L * L') fun H => ∑ i ∈ s, c i * φ i H := by
  choose φ' hφ' e using h
  choose P' s' c' x hs' e' using hφ'
  refine ⟨_, ⟨_, s.sigma s', fun j => c j.1 * c' j.1 j.2, fun j => x j.1 j.2, ?_, fun _ => rfl⟩, fun H hH => ?_⟩
  · rw [card_sigma]
    exact (sum_le_sum fun i _ => hs' i).trans (by simpa using Nat.mul_le_mul_right L' hs)
  · simp only [sum_sigma, e _ H hH, e', mul_sum, mul_assoc]

/-- A short sum of values of `Φ H`, each of which is a short sum of values of `H`. -/
theorem PointSumOn.comp {Φ : MvPolynomial (Fin m) K → MvPolynomial (Fin m) K} (hφ : IsPointSum L φ)
    (hΦ : ∀ x, PointSumOn 𝒢 L' fun H => eval x (Φ H)) : PointSumOn 𝒢 (L * L') fun H => φ (Φ H) :=
  let ⟨_, _, c, x, hs, e⟩ := hφ
  (PointSumOn.sum hs c fun i => hΦ (x i)).congr fun _ => e _

/-- A value of a homogeneous part of `G` is a coefficient of `z ↦ G (z x)`, and so a combination of few values. -/
theorem exists_homogeneousComponent_eq_sum [Fintype K] {T : ℕ} (hT : T ≤ Fintype.card K) (n : ℕ) :
    ∃ (s : Finset K) (c : K → K), #s ≤ T ∧ ∀ G : MvPolynomial (Fin m) K, G.totalDegree < T →
      ∀ x, eval x (homogeneousComponent n G) = ∑ z ∈ s, c z * eval (z • x) G := by
  classical
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset K)) hT
  have powers {k : ℕ} (hk : k < T) : ∑ z ∈ s, (Lagrange.basis s id z).coeff n * z ^ k = if n = k then 1 else 0 := by
    have := Lagrange.coeff_eq_sum_basis (Set.injOn_id (s : Set K)) (f := Polynomial.X ^ k)
      (by rw [Polynomial.degree_X_pow, hs]; exact Nat.cast_lt.2 hk) n
    rw [Polynomial.coeff_X_pow] at this
    rw [this]
    exact sum_congr rfl fun z _ => by simp [mul_comm]
  refine ⟨s, fun z => (Lagrange.basis s id z).coeff n, hs.le, fun G hG x => ?_⟩
  rw [← sum_homogeneousComponent G]
  simp only [map_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have part := homogeneousComponent_isHomogeneous k G
  simp only [part.eval_smul, ← mul_assoc]
  rw [← sum_mul, powers (by have := mem_range.1 hk; omega), homogeneousComponent_of_mem part]
  split_ifs <;> simp

theorem middle_homogeneousComponent (G : MvPolynomial (Fin m) K) :
    middle b (homogeneousComponent (m * (b - 1)) G) = middle b G := by
  rw [middle, coeff_homogeneousComponent, ite_eq_left (by simp [Finsupp.degree_eq_sum]), middle]

/-- A linear functional on the polynomials of degree below `b` in each variable is `g ↦ middle (τ g)`, where `τ` lists
its values on the monomials in reverse order. -/
theorem exists_eq_middle_mul (hb : 1 ≤ b) (φ : MvPolynomial (Fin m) K →ₗ[K] K) :
    ∃ τ : MvPolynomial (Fin m) K, (∀ i, degreeOf i τ < b) ∧
      ∀ g, (∀ i, degreeOf i g < b) → φ g = middle b (τ * g) := by
  let top : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => b - 1
  refine ⟨∑ e ∈ Iic top, monomial (top - e) (φ (monomial e 1)), fun i => ?_, fun g hg => ?_⟩
  · exact Nat.lt_of_le_sub_one hb <| degreeOf_finsetSum_le fun e _ =>
      (degreeOf_monomial_le _ _ _).trans (Nat.sub_le (b - 1) (e i))
  have below : g.support ⊆ Iic top := fun e he =>
    mem_Iic.2 fun i => Nat.le_sub_one_of_lt ((monomial_le_degreeOf i he).trans_lt (hg i))
  conv_lhs => rw [as_sum g, sum_subset below fun e _ he => by simpa using he]
  rw [map_sum, middle, sum_mul, coeff_sum]
  refine sum_congr rfl fun e he => ?_
  rw [coeff_monomial_mul', ite_eq_left tsub_le_self, tsub_tsub_cancel_of_le (mem_Iic.1 he)]
  simpa [smul_monomial, mul_comm] using φ.map_smul (g.coeff e) (monomial e 1)

theorem totalDegree_mul_lt (hm : 1 ≤ m) {τ g : MvPolynomial (Fin m) K} (hτ : ∀ i, degreeOf i τ < b)
    (hg : ∀ i, degreeOf i g < b) : totalDegree (τ * g) < m * (2 * b) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  calc totalDegree (τ * g) ≤ ∑ i, degreeOf i (τ * g) := totalDegree_le_sum_degreeOf _
    _ < ∑ _i : Fin m, 2 * b := sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
      (degreeOf_mul_le i τ g).trans_lt (by have := hτ i; have := hg i; omega)
    _ = m * (2 * b) := by simp

/-- **Lemma 10.1.** Such a functional is the middle coefficient of a homogeneous polynomial `H g`, whose value at `x` is
a fixed combination of the values of `g` at `2 m b` multiples of `x`. The multiples do not depend on the functional. -/
theorem functional_as_middle [Fintype K] (hm : 1 ≤ m) (hb : 1 ≤ b) (hK : m * (2 * b) ≤ Fintype.card K) :
    ∃ Z : Finset K, #Z ≤ m * (2 * b) ∧ ∀ φ : MvPolynomial (Fin m) K →ₗ[K] K,
      ∃ (H : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K) (c : (Fin m → K) → K → K),
        ∀ g, (∀ i, degreeOf i g < b) → (H g).IsHomogeneous (m * (b - 1)) ∧ middle b (H g) = φ g ∧
          ∀ x, eval x (H g) = ∑ z ∈ Z, c x z * eval (z • x) g := by
  obtain ⟨Z, c, hZ, values⟩ := exists_homogeneousComponent_eq_sum (m := m) hK (m * (b - 1))
  refine ⟨Z, hZ, fun φ => ?_⟩
  obtain ⟨τ, hτ, hφ⟩ := exists_eq_middle_mul hb φ
  refine ⟨homogeneousComponent (m * (b - 1)) ∘ₗ LinearMap.mulLeft K τ, fun x z => c z * eval (z • x) τ, fun g hg =>
    ⟨homogeneousComponent_isHomogeneous _ _, (middle_homogeneousComponent _).trans (hφ g hg).symm, fun x => ?_⟩⟩
  exact (values (τ * g) (totalDegree_mul_lt hm hτ hg) x).trans (by simp only [map_mul, mul_assoc])

end RandomizedEncodings.Sums
