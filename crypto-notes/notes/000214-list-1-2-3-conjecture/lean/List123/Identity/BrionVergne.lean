import List123.Identity.Fractions

/-!
# The theorem of Brion and Vergne

Some of the fractions `1 / f_B` span all of them and are linearly independent together with all their derivatives.

The paper proves this by iterated residues. Here we take the bases without broken circuits. The derivatives of `1 / f_B` are
reciprocals of monomials in the forms of `B`, and among finitely many such reciprocals, one is larger than all the others
far out along a suitable curve.
-/

noncomputable section

open Finset

namespace List123

variable {K σ E : Type*} [Field K] [Fintype σ] [Fintype E] [DecidableEq E] [Arrangement K σ E] {B : Finset E}

/-- A numbering of the forms. -/
def position (e : E) : Fin (Fintype.card E) := Fintype.equivFin E e

/-- A basis has no broken circuit if no form is a combination of the members that come before that form. -/
structure NoBrokenCircuit (B : Finset E) : Prop where
  isBasis : IsBasis B
  exists_later : ∀ e, ∃ x ∈ B, position e ≤ position x ∧ f e ⬝ᵥ dual B x ≠ 0

variable (E) in
/-- The paper's bases `B_1, …, B_d`. -/
def StandardBasis := {B : Finset E // NoBrokenCircuit B}

open Classical in
instance : Fintype (StandardBasis E) := Subtype.fintype _

/-- A broken circuit lets us trade a basis for later ones, so the standard fractions span all the others. -/
theorem IsBasis.frac_mem_span (hB : IsBasis B) (u : E → ℤ) :
    frac u B ∈ Submodule.span K (Set.range fun r : StandardBasis E => frac u r.1) := by
  induction hn : ∑ x ∈ B, (Fintype.card E - position x) using Nat.strong_induction_on generalizing B with | _ n ih
  by_cases h : ∀ e, ∃ x ∈ B, position e ≤ position x ∧ f e ⬝ᵥ dual B x ≠ 0
  · exact Submodule.subset_span ⟨⟨B, hB, h⟩, rfl⟩
  push Not at h
  obtain ⟨e, he⟩ := h
  rw [← partial_fractions u hB.independent (hB.mem_flat e)]
  refine sum_mem fun x hx => ?_
  rw [dlog_mul_frac u (hB.independent.vanishes_dual hx)]
  by_cases hex : f e ⬝ᵥ dual B x = 0
  · simp [hex]
  refine Submodule.smul_mem _ _ (ih _ ?_ (hB.exchange hx hex) rfl)
  rw [← hn, sum_insert fun h => hex (hB.independent.vanishes_dual hx e h), ← add_sum_erase B _ hx]
  have := mt (he x hx) hex
  omega

/-- On the curve where each form `x` of `B` is `t ^ weight x`, every form has a degree at least as large as its weight. -/
private theorem NoBrokenCircuit.exists_curve (hB : NoBrokenCircuit B) {weight : E → ℕ}
    (hweight : ∀ e x, weight e ≤ weight x ↔ position e ≤ position x) :
    ∃ γ : MvPolynomial σ K →ₐ[K] Polynomial K,
      (∀ e, weight e ≤ (γ (linear (f e))).natDegree) ∧ ∀ e ∈ B, (γ (linear (f e))).natDegree = weight e := by
  let γ := MvPolynomial.aeval (R := K) fun i => ∑ x ∈ B, dual B x i • (Polynomial.X : Polynomial K) ^ weight x
  have hγ (e : E) : γ (linear (f e)) = ∑ x ∈ B, (f e ⬝ᵥ dual B x) • Polynomial.X ^ weight x := by
    simp only [γ, linear_apply, map_sum, map_smul, MvPolynomial.aeval_X, smul_sum, dotProduct, sum_smul, mul_smul]
    exact sum_comm
  refine ⟨γ, fun e => ?_, fun e he => by simp +contextual [hγ, hB.isBasis.independent.apply_dual he, he]⟩
  obtain ⟨x, hx, hex, hne⟩ := hB.exists_later e
  have (y : E) : weight x = weight y ↔ x = y := by
    rw [le_antisymm_iff, hweight, hweight, ← le_antisymm_iff]; exact (Fintype.equivFin E).injective.eq_iff
  exact ((hweight e x).2 hex).trans <| Polynomial.le_natDegree_of_ne_zero <| by
    simpa [hγ, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, this, hx] using hne

omit [DecidableEq E] in
/-- Finitely many monomials have different weights when the forms are weighted by the powers of a large number. -/
private theorem exists_weight {ι : Type*} (s : Finset ι) (α : ι → E → ℕ) :
    ∃ weight : E → ℕ, (∀ e, 0 < weight e) ∧ (∀ e x, weight e ≤ weight x ↔ position e ≤ position x) ∧
      ∀ i ∈ s, ∀ k ∈ s, ∑ e, α i e * weight e = ∑ e, α k e * weight e → α i = α k := by
  obtain ⟨N, hN, hα⟩ : ∃ N, 1 < N ∧ ∀ i ∈ s, ∀ e, α i e < N :=
    ⟨(s.sup fun i => univ.sup (α i)) + 2, by omega, fun i hi e => by
      have := (le_sup (f := α i) (mem_univ e)).trans (le_sup (f := fun i => univ.sup (α i)) hi); omega⟩
  refine ⟨fun e => N ^ (position e).1, fun e => Nat.pow_pos (by omega), fun e x => Nat.pow_le_pow_iff_right hN, ?_⟩
  refine fun i hi k hk h => funext fun e => ?_
  -- The exponents are the digits of the weight.
  let digits (i) (hi : i ∈ s) (p) : Fin N := ⟨α i ((Fintype.equivFin E).symm p), hα i hi _⟩
  have : digits i hi = digits k hk := finFunctionFinEquiv.injective <| Fin.ext <| by
    simpa [digits, ← (Fintype.equivFin E).sum_comp, position] using h
  simpa [digits] using congrFun this (Fintype.equivFin E e)

/-- The reciprocals of distinct monomials are linearly independent, if each uses the forms of one standard basis. -/
theorem linearIndependent_reciprocals {ι : Type*} {α : ι → E → ℕ} (hα : α.Injective)
    (hB : ∀ i, ∃ B, NoBrokenCircuit B ∧ ∀ e ∉ B, α i e = 0) : LinearIndependent K fun i => power fun e => -α i e := by
  refine linearIndependent_iff.2 fun c hc => by_contra fun hne => ?_
  -- Take the lightest monomial of a relation, and the curve that belongs to its basis.
  obtain ⟨weight, hpos, hweight, hdistinct⟩ := exists_weight c.support α
  obtain ⟨k, hk, hlightest⟩ := c.support.exists_min_image (fun i => ∑ e, α i e * weight e) (by simpa using hne)
  obtain ⟨B, hB, hkB⟩ := hB k
  obtain ⟨γ, hle, heq⟩ := hB.exists_curve hweight
  have hγ (e : E) : γ (linear (f e)) ≠ 0 := fun h => (hpos e).not_ge (by simpa [h] using hle e)
  -- Clear the denominators.
  obtain ⟨N, hN⟩ : ∃ N : E → ℕ, ∀ i ∈ c.support, ∀ e, α i e ≤ N e := ⟨_, fun i hi e => le_sup (f := (α · e)) hi⟩
  let p (i) : MvPolynomial σ K := ∏ e, linear (f e) ^ (N e - α i e)
  have hp : ∑ i ∈ c.support, c i • p i = 0 := ofPoly_eq_zero.1 <| by
    rw [← mul_zero (power fun e => N e), ← hc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Algebra.mul_smul_comm, ← power_add, map_smul, map_prod]
    refine congrArg _ (prod_congr rfl fun e _ => ?_)
    rw [map_pow, ← zpow_natCast, Nat.cast_sub (hN i hi e)]; rfl
  -- On the curve, the term of the lightest monomial has a higher degree than all the others.
  have hdegree (i) (hi : i ∈ c.support) : (γ (p i)).natDegree + ∑ e, α i e * (γ (linear (f e))).natDegree =
      ∑ e, N e * (γ (linear (f e))).natDegree := by
    rw [map_prod, Polynomial.natDegree_prod _ _ fun e _ => by simp [hγ], ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by rw [map_pow, Polynomial.natDegree_pow, ← add_mul, Nat.sub_add_cancel (hN i hi e)]
  have hlt (i) (hi : i ∈ c.support) (hik : i ≠ k) : (γ (p i)).natDegree < (γ (p k)).natDegree := by
    have : ∑ e, α k e * (γ (linear (f e))).natDegree < ∑ e, α i e * (γ (linear (f e))).natDegree := calc
      _ = ∑ e, α k e * weight e := sum_congr rfl fun e _ => by by_cases he : e ∈ B <;> simp [heq, hkB, he]
      _ < ∑ e, α i e * weight e := (hlightest i hi).lt_of_ne' fun h => hik (hα (hdistinct i hi k hk h))
      _ ≤ _ := sum_le_sum fun e _ => Nat.mul_le_mul_left _ (hle e)
    linarith [hdegree i hi, hdegree k hk]
  have := congrArg (fun q => (γ q).coeff (γ (p k)).natDegree) hp
  simp only [map_sum, map_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul] at this
  rw [sum_eq_single_of_mem k hk fun i hi hik => by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hlt i hi hik), smul_zero]] at this
  have hpk : γ (p k) ≠ 0 := by simp [p, prod_eq_zero_iff, hγ]
  simp [Finsupp.mem_support_iff.1 hk, hpk] at this

open MvPolynomial

/-- Every operator is a polynomial in the derivatives along the dual basis of `B`. -/
theorem IsBasis.exists_aeval_eq (hB : IsBasis B) (P : DiffOp σ K) :
    ∃ P' : MvPolynomial B K, aeval (fun x : B => ξ (dual B x)) P' = P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨C a, by simp⟩
  | add P Q hP hQ => exact ⟨hP.choose + hQ.choose, by rw [map_add, hP.choose_spec, hQ.choose_spec]⟩
  | mul_X P i hP =>
    refine ⟨hP.choose * ∑ x : B, (f x.1 ⬝ᵥ Pi.single i 1) • X x, ?_⟩
    have := congrArg linear (hB.sum_dual (Pi.single i 1))
    rw [linear_single, ← sum_coe_sort] at this
    simp only [map_mul, hP.choose_spec, ← this, map_sum, map_smul, aeval_X]

/-- The exponents in the denominator of the derivative `∂^β (1 / f_B)`. -/
def poleOrder (B : Finset E) (β : B →₀ ℕ) (e : E) : ℕ := if h : e ∈ B then β ⟨e, h⟩ + 1 else 0

variable [CharZero K]

theorem monomial_smul_frac (hB : Independent B) (β : B →₀ ℕ) : ∃ c : K, c ≠ 0 ∧
    aeval (fun x : B => ξ (dual B x)) (monomial β (1 : K)) • frac 0 B = c • power fun e => -poleOrder B β e := by
  induction β using exponent_induction with
  | zero => exact ⟨1, one_ne_zero, by simp [frac_eq_power, poleOrder]⟩
  | succ β x ih =>
    obtain ⟨c, hc, ih⟩ := ih
    refine ⟨c * (-poleOrder B β x : ℤ), mul_ne_zero hc (Int.cast_ne_zero.2 (by simp [poleOrder]; omega)), ?_⟩
    rw [monomial_add_single, pow_one, mul_comm, map_mul, aeval_X, mul_smul, ih, smul_comm,
      ξ_dual_smul_power hB x.2 fun e he => by simp [poleOrder, he], mul_smul]
    congr 3 with e
    by_cases hex : e = x
    · simp [poleOrder, hex]; omega
    · simp [poleOrder, hex, Subtype.ext_iff]

/-- **Brion and Vergne.** The standard fractions are linearly independent over the differential operators. -/
theorem brion_vergne : LinearIndependent (DiffOp σ K) fun r : StandardBasis E => frac 0 r.1 := by
  refine Fintype.linearIndependent_iff.2 fun P hP r => ?_
  choose P' hP' using fun r : StandardBasis E => r.2.isBasis.exists_aeval_eq (P r)
  choose c hc hderiv using fun r : StandardBasis E => monomial_smul_frac r.2.isBasis.independent
  have independent := linearIndependent_reciprocals (α := fun i : Σ r : StandardBasis E, r.1 →₀ ℕ => poleOrder i.1.1 i.2)
    (by
      rintro ⟨r, β⟩ ⟨r', β'⟩ h
      obtain rfl : r = r' := Subtype.ext <| Finset.ext fun e => by simpa [poleOrder] using congrArg (· e ≠ 0) h
      exact congrArg _ (Finsupp.ext fun x => by simpa [poleOrder] using congrFun h x))
    fun i => ⟨_, i.1.2, fun e he => dite_eq_right he⟩
  have := linearIndependent_iff'.1 independent (univ.sigma fun r => (P' r).support)
    (fun i => (P' i.1).coeff i.2 * c i.1 i.2) <| by
      rw [← hP, sum_sigma]
      refine sum_congr rfl fun r _ => ?_
      conv_rhs => rw [← hP', (P' r).as_sum, map_sum, sum_smul]
      refine sum_congr rfl fun β _ => ?_
      rw [mul_smul, ← hderiv, ← smul_assoc, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [← hP', show P' r = 0 from eq_zero_iff.2 fun β => by simpa [hc] using this ⟨r, β⟩, map_zero]

/-- In particular, `1 / f_B` satisfies no differential equation with constant coefficients. -/
theorem IsBasis.smul_frac_ne_zero (hB : IsBasis B) {D : DiffOp σ K} (hD : D ≠ 0) : D • frac 0 B ≠ 0 := by
  have := (Module.Basis.span (brion_vergne (E := E))).smul_eq_zero (c := D)
    (x := ⟨frac 0 B, Submodule.span_subset_span K _ _ (hB.frac_mem_span 0)⟩)
  simpa [hD, frac_zero_ne_zero] using this

end List123
