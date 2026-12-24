import Shared.Algebra.MvPolynomial.SchwartzZippel
import ShamirLeakage.ListRecovery.HiddenDerivatives
import ShamirLeakage.ListRecovery.Taylor

/-!
# Eliminating the denominator (Lemma 17.3)

The relation among the derivatives holds not only for `(g, q)` but for every multiple `(u g, u q)` with `deg u ≤ D`, and
`u` can be chosen to give the denominator any derivatives at `x` that we like. So we fix these once and for all, at a
point where the relation does not vanish, and what is left is a differential equation for `g / q` alone. The paper
adjoins indeterminates for the coefficients of `u`. Here it is enough that the field is infinite.
-/

namespace ShamirLeakage.ListRecovery

open Finset Polynomial

variable {K : Type} [Field K] {D : ℕ} {x : K}

/-- A polynomial that does not vanish at `x` has a multiple with any prescribed derivatives there. -/
theorem exists_multiple_congr {q : K[X]} (regular : q.eval x ≠ 0) (D : ℕ) (w : K[X]) :
    ∃ u : K[X], u.natDegree ≤ D ∧ (X - C x) ^ (D + 1) ∣ u * q - w := by
  have coprime := (irreducible_X_sub_C x).coprime_iff_not_dvd.2 (mt dvd_iff_isRoot.1 regular)
  obtain ⟨r, s, bezout⟩ := coprime.pow_left (m := D + 1)
  have degree : ((X - C x) ^ (D + 1)).natDegree = D + 1 := by simp
  have small := natDegree_mod_lt (w * s) (degree.trans_ne D.succ_ne_zero)
  refine ⟨w * s % (X - C x) ^ (D + 1), by omega, -(w * r) - w * s / (X - C x) ^ (D + 1) * q, ?_⟩
  linear_combination w * bezout + q * EuclideanDomain.mod_add_div (w * s) ((X - C x) ^ (D + 1))

theorem eval_derivatives_congr {g g' q q' : K[X]} (hg : (X - C x) ^ (D + 1) ∣ g - g')
    (hq : (X - C x) ^ (D + 1) ∣ q - q') (v : Var D) : (derivatives g q v).eval x = (derivatives g' q' v).eval x := by
  rw [← sub_eq_zero, ← eval_sub, derivatives, derivatives, ← map_sub]
  exact X_sub_C_pow_dvd_iff_hasseDeriv.1 (by cases v.1 <;> assumption) _ v.2.2

theorem exists_hasseDeriv_eq (x : K) (Y : Fin D → K) : ∃ f : K[X], ∀ j : Fin D, (hasseDeriv j f).eval x = Y j := by
  classical
  exact ⟨taylor (-x) (ofFn D Y), fun j => by simp [← taylor_coeff, taylor_taylor]⟩

/-- **Lemma 17.3.** A relation among the derivatives of all small multiples of `(g, q)` gives an equation, of no higher
degree, for the derivatives `Y` of `g / q`. -/
theorem exists_equation [Infinite K] (char : IsUnit ((D + 1).factorial : K)) (x : K) {P : MvPolynomial (Var D) K}
    (hP : P ≠ 0) :
    ∃ Q : MvPolynomial (Fin (D + 1)) K, Q ≠ 0 ∧ Q.totalDegree ≤ P.totalDegree ∧
      ∀ (g q : K[X]) (Y : Fin (D + 1) → K), q.eval x ≠ 0 → (X - C x) ^ (D + 1) ∣ g - taylorPoly x Y * q →
        (∀ u : K[X], u.natDegree ≤ D → MvPolynomial.eval (fun v => (derivatives (u * g) (u * q) v).eval x) P = 0) →
        MvPolynomial.eval Y Q = 0 := by
  obtain ⟨point, generic⟩ := MvPolynomial.exists_eval_ne_zero (mul_ne_zero hP (MvPolynomial.X_ne_zero (false, 0)))
  rw [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at generic
  obtain ⟨g₀, hg₀⟩ := exists_hasseDeriv_eq x fun j => point (true, j)
  obtain ⟨w, hw⟩ := exists_hasseDeriv_eq x fun j => point (false, j)
  have linear (v : Var D) :
      HasDegreeLE (fun Y : Fin (D + 1) → K => (derivatives (taylorPoly x Y * w) w v).eval x) 1 := by
    obtain ⟨- | -, j⟩ := v
    · exact HasDegreeLEIn.const ((hasseDeriv j.val w).eval x)
    · exact hasDegreeLEIn_taylorPoly x (leval x ∘ₗ hasseDeriv j.val ∘ₗ LinearMap.mulRight K w)
        (Y := fun Y : Fin (D + 1) → K => Y) fun i => hasDegreeLE_apply (R := K) i
  obtain ⟨Q, degree, hQ⟩ := (HasDegreeLEIn.of_eval (v := fun y => y) (p := P) le_rfl).comp_affine
    (g := fun Y v => (derivatives (taylorPoly x Y * w) w v).eval x) linear
  refine ⟨Q, ?_, degree, fun g q Y regular series relation => ?_⟩
  · obtain ⟨u, -, hu⟩ := exists_multiple_congr (x := x) (q := w) (by simpa [← hw 0] using generic.2) D g₀
    have series := (pow_dvd_sub_taylorPoly char (x := x) (f := u)).2 fun _ => rfl
    have same := dvd_sub hu (series.mul_right w)
    rw [sub_mul, sub_sub_sub_cancel_left] at same
    rintro rfl
    refine generic.1 (Eq.trans ?_ ((hQ fun j => (derivative^[j] u).eval x).trans (map_zero _)))
    simp only [eval_derivatives_congr same (show _ ∣ w - w by simp)]
    congr 2
    ext ⟨- | -, j⟩
    exacts [(hw j).symm, (hg₀ j).symm]
  · obtain ⟨u, small, hu⟩ := exists_multiple_congr regular D w
    have same : (X - C x) ^ (D + 1) ∣ u * g - taylorPoly x Y * w := by
      convert dvd_add (series.mul_left u) (hu.mul_left (taylorPoly x Y)) using 1
      ring
    rw [← hQ, ← relation u small]
    simp only [eval_derivatives_congr same hu]

end ShamirLeakage.ListRecovery
