import Shared.Algebra.MvPolynomial.Basic
import Shared.Algebra.Polynomial.Taylor
import ShamirLeakage.ListRecovery.Simplex

/-!
# The hidden derivatives (Lemma 17.2, steps 3 and 4)

We look for a polynomial in `X` and the derivatives of `g` and `q` that vanishes to order `M` at `z` whenever
`g(z) = y q(z)`. The derivatives are not known, so they stay variables. But Taylor's formula, run backwards from `X` to
`z`, expresses `g` in terms of `q` and the derivatives, up to a multiple of `(X - z) ^ (D + 1)`. After this
substitution, few monomials occur with a power of `X - z` below `M`, and each of them imposes one linear condition.
-/

noncomputable section

namespace ShamirLeakage.ListRecovery

open Finset Polynomial

/-- The variables: `(true, j)` is the paper's `G_j`, the `j`-th derivative of the numerator, and `(false, j)` is `U_j`,
that of the denominator. After the substitution, `(true, 0)` stands for the remainder `V` instead. -/
abbrev Var (D : ℕ) := Bool × Fin (D + 1)

variable {K : Type} [Field K] {D : ℕ}

/-- The Hasse derivatives for which the variables stand. -/
def derivatives (g q : K[X]) (v : Var D) : K[X] := hasseDeriv v.2 (cond v.1 g q)

/-- The monomial with exponents `u` in `X - x` and the derivatives of `g` and `q`. -/
def monomialOf (x : K) (g q : K[X]) (u : ℕ × (Var D → ℕ)) : K[X] := (X - C x) ^ u.1 * ∏ v, derivatives g q v ^ u.2 v

/-- A bound on the exponents `t` that arise from the exponents `s` with a power of `X - z` below `M`. -/
structure Reaches (M : ℕ) (s t : Var D → ℕ) : Prop where
  remainder : (D + 1) * t (true, 0) < M
  denominator : t (false, 0) ≤ s (true, 0) + s (false, 0)
  order : weight (·.2) t ≤ weight (·.2) s + M

/-! ## The substitution

Its values are polynomials in `T = X - z` whose coefficients are polynomials in the variables. -/

/-- The term `a T ^ h` times the variable `v`. -/
def linearTerm (h : ℕ) (a : K) (v : Var D) : (MvPolynomial (Var D) K)[X] :=
  monomial h (MvPolynomial.C a * MvPolynomial.X v)

/-- What is substituted for each variable. -/
def substitution (y : K) : Var D → (MvPolynomial (Var D) K)[X] :=
  Function.update (linearTerm 0 1) (true, 0) <|
    linearTerm 0 y (false, 0) + linearTerm (D + 1) 1 (true, 0) + ∑ j : Fin D,
      (linearTerm (j + 1) ((-1) ^ j.val) (true, j.succ) + linearTerm (j + 1) (-(-1) ^ j.val * y) (false, j.succ))

/-- The monomial with exponents `u`, after the substitution. -/
def substituted (x z y : K) (u : ℕ × (Var D → ℕ)) : (MvPolynomial (Var D) K)[X] :=
  ((X + C (z - x)) ^ u.1).map MvPolynomial.C * ∏ v, substitution y v ^ u.2 v

/-- Lemma 17.1(c): Taylor's formula, from `X` back to a root. -/
theorem pow_dvd_sum_hasseDeriv {f : K[X]} {z : K} (hz : f.eval z = 0) (n : ℕ) :
    (X - C z) ^ n ∣ ∑ j ∈ range n, hasseDeriv j f * (-(X - C z)) ^ j := by
  have taylor := eval_add_eq_sum_hasseDeriv (f := f.map (C : K →+* K[X])) (n := n + (f.natDegree + 1))
    (natDegree_map_le.trans_lt (by omega)) X (-(X - C z))
  rw [show X + -(X - C z) = C z by ring, eval_map, eval₂_at_apply, hz, map_zero, sum_range_add] at taylor
  simp only [hasseDeriv_map, eval_map, eval₂_C_X] at taylor
  rw [eq_neg_of_add_eq_zero_left taylor.symm, dvd_neg]
  exact dvd_sum fun j _ => Dvd.dvd.mul_left (pow_dvd_pow_of_dvd_of_le (dvd_neg.2 dvd_rfl) (by omega)) _

/-- If `g(z) = y q(z)`, the substitution changes nothing, for a suitable value of the remainder. -/
theorem exists_eval_substituted (x : K) {z y : K} {g q : K[X]} (hit : g.eval z = y * q.eval z) :
    ∃ φ : MvPolynomial (Var D) K →+* K[X], (∀ a, φ (MvPolynomial.C a) = C a) ∧
      ∀ u, eval₂RingHom φ (X - C z) (substituted x z y u) = monomialOf x g q u := by
  obtain ⟨V, hV⟩ := pow_dvd_sum_hasseDeriv (f := g - y • q) (z := z) (by simp [hit]) (D + 1)
  let values : Var D → K[X] := Function.update (derivatives g q) (true, 0) V
  refine ⟨MvPolynomial.eval₂Hom C values, fun a => by simp, ?_⟩
  set ev := eval₂RingHom (MvPolynomial.eval₂Hom C values) (X - C z) with hev
  have term (h a v) : ev (linearTerm h a v) = C a * values v * (X - C z) ^ h := by simp [hev, linearTerm]
  have var (v : Var D) : ev (substitution y v) = derivatives g q v := by
    by_cases hv : v = (true, 0)
    · rw [sum_range_succ', sum_range] at hV
      have pair (j : Fin D) : ev (linearTerm (j + 1) ((-1) ^ j.val) (true, j.succ) +
          linearTerm (j + 1) (-(-1) ^ j.val * y) (false, j.succ)) =
            -(hasseDeriv (j + 1) (g - y • q) * (-(X - C z)) ^ (j.val + 1)) := by
        rw [map_add, term, term, map_sub, map_smul, neg_pow (X - C z)]
        simp [values, derivatives, Fin.succ_ne_zero, smul_eq_C_mul]
        ring
      rw [hv, substitution, Function.update_self, map_add, map_sum, sum_congr rfl fun j _ => pair j, sum_neg_distrib,
        eq_sub_of_add_eq hV, map_add, term, term]
      simp [values, derivatives, smul_eq_C_mul]
      ring
    · simp [substitution, hv, term, values]
  intro u
  simp only [substituted, map_mul, map_prod, map_pow, var, monomialOf]
  simp [hev, Polynomial.map_pow, eval₂_pow]

/-! ## Which monomials occur -/

/-- Every monomial that occurs in `P` with `T ^ h` has weight at most `c + t h`. -/
def WeightLE (w : Var D → ℕ) (t c : ℕ) (P : (MvPolynomial (Var D) K)[X]) : Prop :=
  ∀ h, ∀ s ∈ MvPolynomial.support (P.coeff h), weight w s ≤ c + t * h

namespace WeightLE

variable {w : Var D → ℕ} {t c c' : ℕ} {P P' : (MvPolynomial (Var D) K)[X]}

theorem const (f : K[X]) : WeightLE w t c (f.map MvPolynomial.C) := fun h s hs => by
  rw [coeff_map, MvPolynomial.C_apply] at hs
  simp [mem_singleton.1 (MvPolynomial.support_monomial_subset hs), weight]

theorem term {h : ℕ} {a : K} {v : Var D} (hv : w v ≤ c + t * h) : WeightLE w t c (linearTerm h a v) := fun i s hs => by
  rw [linearTerm, coeff_monomial, MvPolynomial.C_mul_X_eq_monomial] at hs
  split_ifs at hs with hi
  · simpa [mem_singleton.1 (MvPolynomial.support_monomial_subset hs), weight, Finsupp.single_eq_pi_single, ← hi]
      using hv
  · simp at hs

theorem add (hP : WeightLE w t c P) (hP' : WeightLE w t c P') : WeightLE w t c (P + P') := fun h s hs => by
  rw [coeff_add] at hs
  exact (mem_union.1 (MvPolynomial.support_add hs)).elim (hP h s) (hP' h s)

theorem mul (hP : WeightLE w t c P) (hP' : WeightLE w t c' P') : WeightLE w t (c + c') (P * P') := fun h s hs => by
  rw [coeff_mul] at hs
  obtain ⟨⟨i, j⟩, hij, hs⟩ := mem_biUnion.1 (MvPolynomial.support_sum hs)
  obtain ⟨s, left, s', right, rfl⟩ := MvPolynomial.exists_add_of_mem_support_mul hs
  obtain rfl : i + j = h := HasAntidiagonal.mem_antidiagonal.1 hij
  have : weight w ⇑(s + s') = weight w s + weight w s' := dotProduct_add w s s'
  linarith [hP i s left, hP' j s' right]

theorem pow (hP : WeightLE w t c P) (n : ℕ) : WeightLE w t (c * n) (P ^ n) := by
  induction n with
  | zero => simpa using const (w := w) (t := t) (c := 0) (1 : K[X])
  | succ n ih => rw [pow_succ]; exact ih.mul hP

/-- A bound on the weights of the substituted variables gives one for every substituted monomial. -/
theorem substituted {c : Var D → ℕ} (top : w (true, 0) ≤ c (true, 0) + t * (D + 1))
    (others : ∀ v ≠ (true, 0), w v ≤ c v ∧ w v ≤ c (true, 0) + t * v.2) (x z y : K) (u : ℕ × (Var D → ℕ)) :
    WeightLE w t (weight c u.2) (substituted x z y u) := by
  have var (v : Var D) : WeightLE w t (c v) (substitution y v) := by
    by_cases hv : v = (true, 0)
    · rw [hv, substitution, Function.update_self]
      refine ((term (others (false, 0) (by simp)).2).add (term top)).add <|
        sum_induction _ _ (fun _ _ => add) (fun _ _ hs => by simp at hs) fun j _ => ?_
      exact (term (others (true, j.succ) (by simp [Fin.succ_ne_zero])).2).add
        (term (others (false, j.succ) (by simp)).2)
    · rw [substitution, Function.update_of_ne hv]
      exact term (others v hv).1
  have prod (V : Finset (Var D)) : WeightLE w t (∑ v ∈ V, c v * u.2 v) (∏ v ∈ V, substitution y v ^ u.2 v) := by
    induction V using Finset.induction_on with
    | empty => simpa using const (w := w) (t := t) (c := 0) (1 : K[X])
    | insert v V hv ih => rw [sum_insert hv, prod_insert hv]; exact ((var v).pow _).mul ih
  rw [← zero_add (weight c u.2)]
  exact (const _).mul (prod univ)

end WeightLE

theorem reaches_of_mem_support {x z y : K} {u : ℕ × (Var D → ℕ)} {h M : ℕ} (hM : h < M) {t : Var D →₀ ℕ}
    (ht : t ∈ MvPolynomial.support ((substituted x z y u).coeff h)) : Reaches M u.2 t where
  remainder := by
    refine lt_of_le_of_lt ?_ hM
    simpa [weight] using WeightLE.substituted (w := Pi.single (true, 0) (D + 1)) (t := 1) (c := 0)
      (by simp) (fun v hv => by simp [hv]) x z y u h t ht
  denominator := by
    have := WeightLE.substituted (w := Pi.single (false, 0) 1) (t := 0) (c := fun v => if v.2 = 0 then 1 else 0)
      (by simp) (fun v _ => by by_cases hv : v = (false, 0) <;> simp [hv]) x z y u h t ht
    rw [weight, single_one_dotProduct] at this
    simpa [weight, dotProduct, Fintype.sum_prod_type] using this
  order := by
    have := WeightLE.substituted (w := (·.2)) (t := 1) (c := (·.2)) (by simp) (by simp) x z y u h t ht
    omega

/-! ## The linear conditions -/

/-- The coefficient of the unknown `u` in the condition that belongs to the point `(z, y)` and the monomial `t`. -/
def condition (x z y : K) (t u : ℕ × (Var D → ℕ)) : K :=
  ((substituted x z y u).coeff t.1).coeff (Finsupp.equivFunOnFinite.symm t.2)

/-- A combination of monomials that meets the conditions vanishes to order `M` wherever `g(z) = y q(z)`. -/
theorem pow_dvd_of_conditions {x z y : K} {M : ℕ} {U : Finset (ℕ × (Var D → ℕ))} {c : U → K}
    (meets : ∀ h < M, ∀ s ∈ U, ∀ t, Reaches M s.2 t → ∑ u : U, condition x z y (h, t) u * c u = 0)
    {g q : K[X]} (hit : g.eval z = y * q.eval z) : (X - C z) ^ M ∣ ∑ u : U, C (c u) * monomialOf x g q u.val := by
  have formal : X ^ M ∣ ∑ u : U, C (MvPolynomial.C (c u)) * substituted x z y u.val := by
    refine X_pow_dvd_iff.2 fun h hM => MvPolynomial.eq_zero_iff.2 fun t => ?_
    simp only [finsetSum_coeff, coeff_C_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    by_contra ne
    obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero ne
    have := meets h hM u u.2 t (reaches_of_mem_support hM (MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hu)))
    exact ne (by simpa only [condition, Finsupp.equivFunOnFinite_symm_coe, mul_comm] using this)
  obtain ⟨φ, const, value⟩ := exists_eval_substituted (D := D) x hit
  have := _root_.map_dvd (eval₂RingHom φ (X - C z)) formal
  simp only [map_sum, map_mul, map_pow, value] at this
  simpa only [coe_eval₂RingHom, eval₂_X, eval₂_C, const] using this

end ShamirLeakage.ListRecovery
