import RandomizedEncodings.Filter.Coefficients
import RandomizedEncodings.Junk.Lines

/-!
# Homogeneous polynomials at the points of a subfield (Lemma 10.3)

The paper applies a trace to move the coefficients into the subfield `F`. Here only the points lie in `F`, and the
values stay in `K`. Two facts are needed: along a line, the leading coefficient of a homogeneous polynomial is its value
at the direction; and if the degree is below `|F|`, each coefficient is a combination of values.
-/

noncomputable section

namespace RandomizedEncodings.PowerFilter

open Finset

variable {F K M : Type} [Field F] [Field K] [Algebra F K] [AddCommGroup M] [Module F M] {n : ℕ} {P : M → K}

section
open Polynomial

variable (F) in
/-- Along each line `a + z • x`, the function `P` is a polynomial `P x * z ^ n + (lower powers)`. -/
def IsForm (n : ℕ) (P : M → K) : Prop :=
  ∀ a x, ∃ g : K[X], g.natDegree ≤ n ∧ g.coeff n = P x ∧ ∀ z : F, P (a + z • x) = g.eval (algebraMap F K z)

/-- Weights that kill the lower powers of `z` extract `P x` from the values along any line in the direction `x`. -/
theorem IsForm.sum_smul (h : IsForm F n P) {ι : Type} [Fintype ι] {w z : ι → F}
    (kills : ∀ l < n, ∑ β, w β * z β ^ l = 0) (a x : M) : ∑ β, w β • P (a + z β • x) = (∑ β, w β * z β ^ n) • P x := by
  obtain ⟨g, hg, top, value⟩ := h a x
  have expand : ∑ β, w β • P (a + z β • x) = ∑ l ∈ range (n + 1), (∑ β, w β * z β ^ l) • g.coeff l := by
    simp only [value, eval_eq_sum_range' (Nat.lt_add_one_of_le hg), Finset.smul_sum, Finset.sum_smul]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun β _ => by simp only [Algebra.smul_def, map_mul, map_pow]; ring
  rw [expand, sum_range_succ, top, sum_eq_zero fun l hl => by rw [kills l (mem_range.1 hl), zero_smul], zero_add]

end

open MvPolynomial

variable {V : Type} {H : MvPolynomial V K}

/-- The polynomial `t₀ ^ e * H`, as a function on the points over `F`. The new variable `t₀` is `none`. -/
def padded (e : ℕ) (H : MvPolynomial V K) (x : Option V → F) : K :=
  algebraMap F K (x none) ^ e * eval (fun i => algebraMap F K (x (some i))) H

theorem isForm_padded (hH : H.IsHomogeneous n) (e : ℕ) : IsForm F (e + n) (padded (F := F) e H) := fun a x => by
  have homogeneous : (X none ^ e * rename some H).IsHomogeneous (e + n) :=
    (isHomogeneous_X_pow none e).mul hH.rename_isHomogeneous
  refine ⟨restrictLine (algebraMap F K ∘ a) (algebraMap F K ∘ x) _,
    (natDegree_restrictLine_le ..).trans homogeneous.totalDegree_le, ?_⟩
  simp only [Junk.coeff_restrictLine homogeneous, eval_restrictLine]
  simp [padded, eval_rename, Function.comp_def, Algebra.smul_def]

theorem exists_coeff_eq_sum_padded [Fintype F] [Fintype V] [DecidableEq V] (s : V →₀ ℕ)
    (hs : ∀ i, s i < Fintype.card F) :
    ∃ w : (V → F) → F, ∀ (e : ℕ) (H : MvPolynomial V K), H.totalDegree < Fintype.card F →
      H.coeff s = ∑ x, w x • padded e H fun i => i.elim 1 x := by
  refine ⟨fun x => ∏ i, coeffWeight (s i) (x i), fun e H hH => ?_⟩
  have term (s' : V →₀ ℕ) (hs' : s' ∈ H.support) :
      ∑ x : V → F, (∏ i, coeffWeight (s i) (x i)) • (H.coeff s' * ∏ i, algebraMap F K (x i) ^ s' i) =
        if s' = s then H.coeff s' else 0 := by
    have dual := congrArg (fun c => H.coeff s' * algebraMap F K c) (sum_prod_coeffWeight (F := F) (e := s') hs fun i =>
      ((monomial_le_degreeOf i hs').trans (degreeOf_le_totalDegree H i)).trans_lt hH)
    refine Eq.trans ?_ (dual.trans (by by_cases h : s' = s <;> simp [h]))
    simp only [map_sum, mul_sum, Algebra.smul_def, map_mul, map_prod, map_pow, mul_left_comm (H.coeff s')]
  simp only [padded, Option.elim, map_one, one_pow, one_mul, eval_eq', Finset.smul_sum]
  rw [sum_comm, sum_congr rfl term, sum_ite_eq']
  split_ifs with h
  · rfl
  · simpa using h

end RandomizedEncodings.PowerFilter
