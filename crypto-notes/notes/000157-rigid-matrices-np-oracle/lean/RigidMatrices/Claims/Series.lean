import RigidMatrices.Curve.Laws

/-! # Power series up to a given precision -/

noncomputable section

namespace RigidMatrices.Claims

open Finset PowerSeries

variable {R : Type} [CommRing R] {μ M e : ℕ} {f f' g g' : R⟦X⟧}

theorem coeff_mul_range (k : ℕ) (f g : R⟦X⟧) : coeff k (f * g) = ∑ i ∈ range (k + 1), coeff i f * coeff (k - i) g := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

open Classical in
/-- The series that has the given first coefficients, and then zeros. -/
def ofJet (x : Fin M → R) : R⟦X⟧ := Polynomial.ofFn M x

theorem ofJet_eq_sum (x : Fin M → R) : ofJet x = ∑ i : Fin M, monomial i (x i) := by
  classical
  rw [ofJet, Polynomial.ofFn_eq_sum_monomial, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  simp

theorem coeff_ofJet (x : Fin M → R) (k : ℕ) : coeff k (ofJet x) = ∑ i : Fin M, if i.val = k then x i else 0 := by
  simp only [ofJet_eq_sum, map_sum, coeff_monomial, eq_comm (a := k)]

@[simp] theorem coeff_ofJet_val (x : Fin M → R) (k : Fin M) : coeff k (ofJet x) = x k := by simp [ofJet]

theorem coeff_ofJet_of_le (x : Fin M → R) {k : ℕ} (h : M ≤ k) : coeff k (ofJet x) = 0 := by simp [ofJet, h]

/-- A series agrees with its truncation. -/
theorem agree_ofJet (f : R⟦X⟧) (le : μ ≤ M) : Agree μ (ofJet fun k : Fin M => coeff k f) f :=
  fun k hk => coeff_ofJet_val _ ⟨k, hk.trans_le le⟩

theorem agree_mul (h : Agree μ f f') (h' : Agree μ g g') : Agree μ (f * g) (f' * g') := fun k hk => by
  simp only [coeff_mul_range]
  exact sum_congr rfl fun i hi => by rw [h i (by have := mem_range.1 hi; omega), h' _ (by omega)]

theorem agree_sum {ι : Type} {I : Finset ι} {f g : ι → R⟦X⟧} (h : ∀ i ∈ I, Agree μ (f i) (g i)) :
    Agree μ (∑ i ∈ I, f i) (∑ i ∈ I, g i) := fun k hk => by
  simp only [map_sum]
  exact sum_congr rfl fun i hi => h i hi k hk

/-- The series without its first `e` terms, divided by `X ^ e`. -/
def drop (e : ℕ) (f : R⟦X⟧) : R⟦X⟧ := mk fun k => coeff (k + e) f

@[simp] theorem coeff_drop (k : ℕ) : coeff k (drop e f) = coeff (k + e) f := coeff_mk _ _

theorem X_pow_mul_drop (h : ∀ k < e, coeff k f = 0) : X ^ e * drop e f = f := PowerSeries.ext fun k => by
  rw [coeff_X_pow_mul']
  split_ifs with le
  · rw [coeff_drop, Nat.sub_add_cancel le]
  · exact (h k (by omega)).symm

/-- A factor with constant term 1 can be canceled. -/
theorem coeff_eq_zero_of_mul (one : coeff 0 g = 1) (h : ∀ k < μ, coeff k (f * g) = 0) : ∀ k < μ, coeff k f = 0 := by
  have unit : IsUnit g := isUnit_iff_constantCoeff.2 (coeff_zero_eq_constantCoeff_apply g ▸ one ▸ isUnit_one)
  exact X_pow_dvd_iff.1 (unit.dvd_mul_right.1 (X_pow_dvd_iff.2 h))

/-- If `q` is a power of the size of the field, then `f(X) ^ q = f(X ^ q)`. -/
theorem coeff_pow_card {K : Type} [Field K] [Fintype K] {n q : ℕ} (hq : q = Fintype.card K ^ e) (f : Series K n)
    (k : ℕ) : coeff k (f ^ q) = if q ∣ k then coeff (k / q) f else 0 := by
  have atPlace (g : K⟦X⟧) : coeff k (g ^ q) = if q ∣ k then coeff (k / q) g else 0 := by
    have ne : q ≠ 0 := hq ▸ pow_ne_zero e Fintype.card_ne_zero
    rw [← coeff_expand q ne, ← FiniteField.pow_card_pow e (coeff k (expand q ne g)), ← hq]
    obtain ⟨p, _, d, prime, card⟩ := FiniteField.card' K
    have := Fact.mk prime
    obtain rfl : q = p ^ (d * e) := by rw [hq, card, pow_mul]
    exact congrArg (coeff k) (MvPowerSeries.map_iterateFrobenius_expand p prime.ne_zero g (d * e)).symm
  funext P
  simpa [← map_pow, ite_apply] using atPlace (f.map (Pi.evalRingHom _ P))

end RigidMatrices.Claims
