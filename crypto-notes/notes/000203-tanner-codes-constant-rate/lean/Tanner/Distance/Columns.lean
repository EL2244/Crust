import Tanner.Series.Taylor
import Shared.Algebra.Polynomial.Taylor

/-!
# A Taylor expansion along one vertex

There are two parts here, and `i.rev` is the part other than `i`. Along a vertex of part `i`, write a Taylor expansion
as a series in the other variable. Its `j`th coefficient is a polynomial in `xᵢ` whose degree grows linearly with `j`,
and a step along the vertex translates that polynomial.
-/

noncomputable section

namespace Tanner.Stepanov
open Finset Polynomial

variable {F Ω : Type} [Field F]

/-- The monomial with the exponent `k` in `xᵢ` and `j` in the other variable. -/
def exponents (i : Fin 2) (k j : ℕ) : Fin 2 →₀ ℕ := .single i k + .single i.rev j

theorem rev_ne : ∀ i : Fin 2, i.rev ≠ i := by decide

theorem eq_or_eq_rev : ∀ l i : Fin 2, l = i ∨ l = i.rev := by decide

@[simp] theorem exponents_self (i : Fin 2) (k j : ℕ) : exponents i k j i = k := by
  simp [exponents, rev_ne]

@[simp] theorem exponents_other (i : Fin 2) (k j : ℕ) : exponents i k j i.rev = j := by
  simp [exponents, (rev_ne i).symm]

theorem exponents_rev (i : Fin 2) (k j : ℕ) : exponents i.rev j k = exponents i k j := by
  rw [exponents, exponents, Fin.rev_rev, add_comm]

theorem exists_exponents (i : Fin 2) (m : Fin 2 →₀ ℕ) : ∃ k j, exponents i k j = m :=
  ⟨m i, m i.rev, Finsupp.ext fun l => by rcases eq_or_eq_rev l i with rfl | rfl <;> simp⟩

/-- A polynomial in two variables, as a polynomial whose coefficients are polynomials in `xᵢ`. -/
def columns (i : Fin 2) : MvPolynomial (Fin 2) F →+* F[X][X] :=
  MvPolynomial.eval₂Hom (C.comp C) fun l => if l = i then C X else X

theorem coeff_columns (i : Fin 2) (p : MvPolynomial (Fin 2) F) (k j : ℕ) :
    ((columns i p).coeff j).coeff k = p.coeff (exponents i k j) := by
  induction p using MvPolynomial.induction_on' with
  | add p p' hp hp' => rw [map_add, coeff_add, coeff_add, hp, hp', AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | monomial m c =>
    obtain ⟨k', j', rfl⟩ := exists_exponents i m
    have image : columns i (MvPolynomial.monomial (exponents i k' j') c) = monomial j' (monomial k' c) := by
      simp [columns, exponents, MvPolynomial.monomial_add_single, ← MvPolynomial.C_mul_X_pow_eq_monomial, rev_ne,
        ← C_mul_X_pow_eq_monomial]
    have same : exponents i k' j' = exponents i k j ↔ j' = j ∧ k' = k :=
      ⟨fun h => ⟨by simpa using congrArg (· i.rev) h, by simpa using congrArg (· i) h⟩, fun h => by rw [h.1, h.2]⟩
    by_cases hj : j' = j <;> simp only [image, MvPolynomial.coeff_monomial, same] <;> simp [coeff_monomial, hj]

theorem columns_taylor (i : Fin 2) (t : F) (p : MvPolynomial (Fin 2) F) (j : ℕ) :
    (columns i (p.taylor (Pi.single i t))).coeff j = taylor t ((columns i p).coeff j) := by
  suffices columns i (p.taylor (Pi.single i t)) = (columns i p).map (compRingHom (X + C t)) by
    rw [this, coeff_map]; rfl
  induction p using MvPolynomial.induction_on with
  | C c => simp [columns]
  | add p p' hp hp' => rw [map_add, map_add, map_add, Polynomial.map_add, hp, hp']
  | mul_X p l hp =>
    rw [map_mul, map_mul, map_mul, Polynomial.map_mul, hp]
    exact congrArg _ (by by_cases h : l = i <;> simp [columns, h])

variable {H : Hypergraph F 2 Ω} {b : Fin 2 → Fin 2 → ℕ} {D : ℕ} {ψ : Ω → MvPowerSeries (Fin 2) F}

theorem natDegree_columns_le {i : Fin 2} {p : MvPolynomial (Fin 2) F} (hp : HasExcess b i D p) (j : ℕ) :
    ((columns i p).coeff j).natDegree ≤ D + b i i.rev * j := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => by_contra fun ne => ?_
  have other : ∀ i : Fin 2, univ.erase i = {i.rev} := by decide
  have := hp (exponents i k j) (MvPolynomial.mem_support_iff.2 (coeff_columns i p k j ▸ ne))
  rw [other, sum_singleton, exponents_self, exponents_other] at this
  omega

/-- Along a vertex, the `j`th coefficients of an expansion are the translates of one polynomial. -/
theorem exists_column (hψ : IsTaylor H b D ψ) (i : Fin 2) (ω : Ω) (j : ℕ) :
    ∃ f : F[X], f.natDegree ≤ D + b i i.rev * j ∧
      ∀ t k, (taylor t f).coeff k = MvPowerSeries.coeff (exponents i k j) (ψ (H.line i ω t)) := by
  -- There is such a polynomial to every precision.
  have approximate (P : ℕ) : ∃ f : F[X], f.natDegree ≤ D + b i i.rev * j ∧
      ∀ t, ∀ k ≤ P, (taylor t f).coeff k = MvPowerSeries.coeff (exponents i k j) (ψ (H.line i ω t)) := by
    obtain ⟨p, excess, agree⟩ := hψ i ω (P + j + 1)
    refine ⟨_, natDegree_columns_le excess j, fun t k hk => ?_⟩
    rw [← columns_taylor, coeff_columns, jet_eq_iff.1 (agree t), coeff_toSeries]
    intro l
    rcases eq_or_eq_rev l i with rfl | rfl <;> simp only [exponents_self, exponents_other] <;> omega
  choose f degree agree using approximate
  -- It stops changing once the precision reaches its degree.
  generalize D + b i i.rev * j = N at degree ⊢
  refine ⟨f N, degree N, fun t k => ?_⟩
  have stable : f N = f (N + k) := (ext_iff_natDegree_le (degree _) (degree _)).2 fun l hl => by
    simpa using (agree N 0 l hl).trans (agree (N + k) 0 l (by omega)).symm
  rw [stable, agree _ t k (by omega)]

/-- An expansion that is zero at one edge is zero at its neighbours. -/
theorem eq_zero_line (hψ : IsTaylor H b D ψ) (hH : H.IsAdditive) (i : Fin 2) (ω : Ω) (t : F) (zero : ψ ω = 0) :
    ψ (H.line i ω t) = 0 := by
  ext m
  obtain ⟨k, j, rfl⟩ := exists_exponents i m
  obtain ⟨f, -, hf⟩ := exists_column hψ i ω j
  obtain rfl : f = 0 := Polynomial.ext fun k => by simpa [hH.zero, zero] using hf 0 k
  simp [← hf]

end Tanner.Stepanov
