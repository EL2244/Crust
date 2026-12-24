import Shared.LinearAlgebra.Subspaces
import ShamirLeakage.ListRecovery.Ansatz

/-!
# A relation among the derivatives (Lemma 17.2)

There are more unknowns than conditions, so some nonzero polynomial in `X` and the derivatives of `g` and `q` vanishes
to high order at every point that `g / q` hits. If it hits many, the polynomial has more roots than its degree.

We keep only what the resulting identity says at one point `x`, after dividing by the highest possible power of
`X - x`. That is a nonzero polynomial relation among the `2 D + 2` values at `x` of the derivatives.
-/

noncomputable section

namespace ShamirLeakage.ListRecovery

open Finset Polynomial

variable {K : Type} [Field K] {D : ℕ}

open Classical in
/-- The places `z` at which the fraction `g / q` passes through one of the given points `(z, y)`. -/
def hits (points : Finset (K × K)) (g q : K[X]) : Finset K :=
  {P ∈ points | g.eval P.1 = P.2 * q.eval P.1}.image Prod.fst

theorem mem_hits {points : Finset (K × K)} {g q : K[X]} {z : K} :
    z ∈ hits points g q ↔ ∃ y, (z, y) ∈ points ∧ g.eval z = y * q.eval z := by
  simp [hits]

theorem natDegree_monomialOf_le {deg : Bool → ℕ} {g q : K[X]} (hg : g.natDegree ≤ deg true)
    (hq : q.natDegree ≤ deg false) (x : K) (u : ℕ × (Var D → ℕ)) :
    (monomialOf x g q u).natDegree ≤ u.1 + weight (deg ·.1) u.2 := by
  refine natDegree_mul_le_of_le (by simp) ((natDegree_prod_le _ _).trans (sum_le_sum fun ⟨b, j⟩ _ => ?_))
  rw [mul_comm]
  refine natDegree_pow_le_of_le _ ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans ?_))
  cases b <;> assumption

/-- The identity (17.2). -/
theorem Ansatz.exists_identity {deg : Bool → ℕ} {τ : ℝ} (A : Ansatz D deg τ) {points : Finset (K × K)}
    (enough : #points * #A.conditions < #A.unknowns) (x : K) :
    ∃ c : A.unknowns → K, c ≠ 0 ∧ ∀ g q : K[X], g.natDegree ≤ deg true → q.natDegree ≤ deg false →
      τ ≤ #(hits points g q) → ∑ u : A.unknowns, C (c u) * monomialOf x g q u.val = 0 := by
  obtain ⟨c, nonzero, solves⟩ := Matrix.exists_ne_zero_mulVec_eq_zero_of_card_lt
    (Matrix.of fun (r : points × A.conditions) (u : A.unknowns) => condition x r.1.val.1 r.1.val.2 r.2.val u.val)
    (by simpa using enough)
  refine ⟨c, nonzero, fun g q hg hq many => ?_⟩
  by_contra ne
  set F := ∑ u : A.unknowns, C (c u) * monomialOf x g q u.val with hF
  have roots : #(hits points g q) * A.M ≤ F.natDegree := by
    refine (card_nsmul_le_sum _ _ _ fun z hz => ?_).trans (sum_rootMultiplicity_le_natDegree F (hits points g q))
    obtain ⟨y, point, hit⟩ := mem_hits.1 hz
    exact (le_rootMultiplicity_iff ne).2 <| pow_dvd_of_conditions
      (fun h hM u hu t ht => congrFun solves (⟨_, point⟩, ⟨_, A.covers h hM u hu t ht⟩)) hit
  have lead : ∑ u : A.unknowns, c u * (monomialOf x g q u.val).coeff F.natDegree ≠ 0 := by
    simp only [← coeff_C_mul, ← finsetSum_coeff]
    exact leadingCoeff_ne_zero.2 ne
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero lead
  have degree : (#(hits points g q) * A.M : ℝ) ≤ (u.val.1 + weight (deg ·.1) u.val.2 : ℕ) := by
    exact_mod_cast (roots.trans (le_natDegree_of_ne_zero (right_ne_zero_of_mul hu))).trans
      (natDegree_monomialOf_le hg hq x u.val)
  linarith [A.degree_lt u u.2, mul_le_mul_of_nonneg_right many A.M.cast_nonneg]

/-- The terms of an identity with the lowest power of `X - x` give a relation among the values at `x`. -/
theorem exists_relation_at (x : K) {U : Finset (ℕ × (Var D → ℕ))} {c : U → K} (nonzero : c ≠ 0) {B : ℕ}
    (total : ∀ u ∈ U, ∑ v, u.2 v ≤ B) :
    ∃ P : MvPolynomial (Var D) K, P ≠ 0 ∧ P.totalDegree ≤ B ∧ ∀ g q : K[X],
      ∑ u : U, C (c u) * monomialOf x g q u.val = 0 →
        MvPolynomial.eval (fun v => (derivatives g q v).eval x) P = 0 := by
  classical
  obtain ⟨low, hlow, lowest⟩ := exists_min_image ({u | c u ≠ 0} : Finset U) (·.val.1) <| by
    obtain ⟨u, hu⟩ := Function.ne_iff.1 nonzero
    exact ⟨u, mem_filter.2 ⟨mem_univ u, hu⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hlow lowest
  refine ⟨∑ u : U, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u.val.2) (c u * 0 ^ (u.val.1 - low.val.1)),
    MvPolynomial.ne_zero_iff.2 ⟨Finsupp.equivFunOnFinite.symm low.val.2, ?_⟩, ?_, fun g q identity => ?_⟩
  · rw [MvPolynomial.coeff_sum, Fintype.sum_eq_single low fun u hu => ?_]
    · simpa [MvPolynomial.coeff_monomial] using hlow
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff, Equiv.apply_eq_iff_eq, mul_eq_zero, or_iff_not_imp_left]
    exact fun same hc => zero_pow fun h => hu (Subtype.ext (Prod.ext (by have := lowest u hc; omega) same))
  · refine MvPolynomial.totalDegree_finsetSum_le fun u _ => (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    exact (Finsupp.sum_id_eq_sum _).trans_le (total u u.2)
  · have divided : ∑ u : U, C (c u) * monomialOf x g q (u.val.1 - low.val.1, u.val.2) = 0 := by
      refine mul_left_cancel₀ (pow_ne_zero low.val.1 (X_sub_C_ne_zero x)) ?_
      rw [mul_zero, mul_sum, ← identity]
      refine sum_congr rfl fun u _ => ?_
      by_cases hc : c u = 0
      · simp [hc]
      · rw [monomialOf, monomialOf, ← pow_mul_pow_sub _ (lowest u hc)]
        ring
    simpa [eval_finsetSum, monomialOf, eval_prod, MvPolynomial.eval_monomial, mul_assoc] using
      congrArg (eval x) divided

/-- **Lemma 17.2.** One relation holds among the derivatives at `x` of all `g` and `q` that hit many of the points. -/
theorem exists_relation {δ ℓ τ : ℝ} {a b : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 3) (hℓ : 0 < ℓ) (hτ : 0 < τ)
    (large : 3 ≤ δ * D) (larger : 2000 * ℓ / δ ^ 3 ≤ D ^ (δ / 2)) (hdeg : (1 + 3 * δ) * (a + b) ≤ τ)
    {points : Finset (K × K)} (few : #points ≤ 2 * ℓ * τ) (x : K) :
    ∃ P : MvPolynomial (Var D) K, P ≠ 0 ∧ P.totalDegree ≤ 12 * D ^ 4 ∧
      ∀ g q : K[X], g.natDegree ≤ a → q.natDegree ≤ b → τ ≤ #(hits points g q) →
        MvPolynomial.eval (fun v => (derivatives g q v).eval x) P = 0 := by
  obtain ⟨A, enough⟩ := exists_ansatz (deg := fun c => cond c a b) hδ hδ' hℓ hτ large larger hdeg
  obtain ⟨c, nonzero, identity⟩ := A.exists_identity (points := points)
    (by exact_mod_cast (mul_le_mul_of_nonneg_right few (Nat.cast_nonneg _)).trans_lt enough) x
  obtain ⟨P, hP, degree, relation⟩ := exists_relation_at x nonzero A.total_le
  exact ⟨P, hP, degree, fun g q hg hq many => relation g q (identity g q hg hq many)⟩

end ShamirLeakage.ListRecovery
