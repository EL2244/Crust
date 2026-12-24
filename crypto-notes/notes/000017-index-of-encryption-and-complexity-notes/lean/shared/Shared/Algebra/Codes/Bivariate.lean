import Shared.Algebra.Polynomial.Roots

/-! # Polynomials in two variables

They are written as elements of `F[X][X]`: polynomials in an outer variable `Y` whose coefficients are polynomials in an inner
variable `X`. So `p.natDegree` is the degree in `Y`, and `(swap p).natDegree` is the degree in `X`, where Mathlib's
`Polynomial.Bivariate.swap` exchanges the two variables. -/

noncomputable section

open Finset

namespace Polynomial.Bivariate

variable {F : Type*} [Field F] {p : F[X][X]}

/-- `atX x p` is the polynomial `p(x, Y)` in `Y`. The polynomial `p(X, y)` is `atX y (swap p)`. -/
def atX (x : F) : F[X][X] →+* F[X] := mapRingHom (evalRingHom x)

@[simp] theorem coeff_atX (x : F) (p : F[X][X]) (j : ℕ) : (atX x p).coeff j = (p.coeff j).eval x := coeff_map _ j

theorem natDegree_atX_le (x : F) (p : F[X][X]) : (atX x p).natDegree ≤ p.natDegree := natDegree_map_le

theorem atX_smul (x a : F) (p : F[X][X]) : atX x (a • p) = a • atX x p := by ext j; simp

@[simp] theorem coeff_swap (p : F[X][X]) (i j : ℕ) : ((swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    rw [swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : n = j <;> simp [h, eq_comm (a := j)]

theorem swap_ne_zero (h : p ≠ 0) : swap p ≠ 0 := fun e => h (by rw [← swap_swap_apply p, e, map_zero])

theorem natDegree_coeff_le (p : F[X][X]) (j : ℕ) : (p.coeff j).natDegree ≤ (swap p).natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by rw [← coeff_swap, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]

/-- Substituting `ψ(X)` for `Y`, and then a value for `X`. -/
theorem eval_eval (p : F[X][X]) (ψ : F[X]) (x : F) : (p.eval ψ).eval x = (atX x p).eval (ψ.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, eval_add, hp, hq]
  | monomial n a => simp [atX]

theorem atX_swap (y : F) (p : F[X][X]) : atX y (swap p) = p.eval (C y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, eval_add, hp, hq]
  | monomial n a =>
    ext i
    rw [swap_monomial, coeff_atX, coeff_mul_C, eval_monomial, ← map_pow, coeff_mul_C]
    simp

/-- The value `p(x, y)` can be found in either order. -/
theorem eval_atX_swap (p : F[X][X]) (x y : F) : (atX y (swap p)).eval x = (atX x p).eval y := by
  rw [atX_swap, eval_eval, eval_C]

theorem eval_atX (p : F[X][X]) (x y : F) : (atX x p).eval y = p.evalEval x y := map_evalRingHom_eval x y p

/-- A nonzero polynomial vanishes on no more lines `X = x` than its degree in `X`. -/
theorem card_le_of_atX_eq_zero (hp : p ≠ 0) {S : Finset F} (h : ∀ x ∈ S, atX x p = 0) : #S ≤ (swap p).natDegree :=
  (card_le_natDegree_of_eval_eq_zero (leadingCoeff_ne_zero.2 hp) fun x hx => by
    rw [leadingCoeff, ← coeff_atX, h x hx, coeff_zero]).trans (natDegree_coeff_le p _)

/-! ## Interpolation -/

/-- The polynomial with coefficient `c (i, j)` at `X ^ i Y ^ j`, for the pairs `(i, j)` in `S`. -/
def ofCoeffs (S : Finset (ℕ × ℕ)) : (S → F) →ₗ[F] F[X][X] where
  toFun c := ∑ m : S, c m • monomial m.1.2 (monomial m.1.1 (1 : F))
  map_add' c d := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

variable {S : Finset (ℕ × ℕ)} {c : S → F}

theorem coeff_ofCoeffs (c : S → F) (i j : ℕ) :
    ((ofCoeffs S c).coeff j).coeff i = ∑ m : S, if m.1 = (i, j) then c m else 0 := by
  show ((∑ m : S, c m • monomial m.1.2 (monomial m.1.1 (1 : F))).coeff j).coeff i = _
  rw [← lcoeff_apply j, map_sum, ← lcoeff_apply i, map_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [lcoeff_apply, coeff_smul, coeff_monomial, Prod.ext_iff]
  by_cases h : m.1.2 = j <;> simp [h, coeff_monomial]

theorem mem_of_coeff_ofCoeffs_ne_zero {i j : ℕ} (h : ((ofCoeffs S c).coeff j).coeff i ≠ 0) : (i, j) ∈ S :=
  Classical.byContradiction fun hS => h ((coeff_ofCoeffs c i j).trans
    (sum_eq_zero fun (m : S) _ => ite_eq_right fun e : m.1 = (i, j) => hS (e ▸ m.2)))

theorem eq_zero_of_ofCoeffs_eq_zero (h : ofCoeffs S c = 0) : c = 0 := _root_.funext fun m => by
  have := coeff_ofCoeffs c m.1.1 m.1.2
  rw [h, sum_eq_single m (fun m' _ hm => ite_eq_right fun e => hm (Subtype.ext e)) (by simp)] at this
  simpa using this.symm

theorem natDegree_ofCoeffs_le {n : ℕ} (h : ∀ m ∈ S, m.2 ≤ n) : (ofCoeffs S c).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ hj => Polynomial.ext fun _ =>
    Classical.byContradiction fun h0 => not_le.2 hj (h _ (mem_of_coeff_ofCoeffs_ne_zero h0))

theorem natDegree_swap_ofCoeffs_le {n : ℕ} (h : ∀ m ∈ S, m.1 ≤ n) : (swap (ofCoeffs S c)).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => Polynomial.ext fun j => (coeff_swap _ i j).trans <|
    Classical.byContradiction fun h0 => not_le.2 hi (h _ (mem_of_coeff_ofCoeffs_ne_zero h0))

/-- If there are more monomials than points, then some nonzero combination of the monomials vanishes at all the points. -/
theorem exists_vanishing {Z : Finset (F × F)} (h : #Z < #S) :
    ∃ c : S → F, ofCoeffs S c ≠ 0 ∧ ∀ z ∈ Z, (atX z.1 (ofCoeffs S c)).eval z.2 = 0 := by
  let φ : (S → F) →ₗ[F] Z → F :=
    { toFun := fun c z => (atX z.1.1 (ofCoeffs S c)).eval z.1.2
      map_add' := fun c d => by ext z; simp
      map_smul' := fun a c => by ext z; simp [atX_smul] }
  obtain ⟨c, hc, h0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := φ) (by simpa using h))
  exact ⟨c, mt eq_zero_of_ofCoeffs_eq_zero h0, fun z hz => congrFun (LinearMap.mem_ker.1 hc) ⟨z, hz⟩⟩

end Polynomial.Bivariate
