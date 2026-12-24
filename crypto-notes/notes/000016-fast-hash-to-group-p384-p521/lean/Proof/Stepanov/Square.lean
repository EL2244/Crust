import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Tactic.LinearCombination

/-! # Polynomials that are not a constant times a square -/
namespace HashToGroup.Proof.Stepanov
open Polynomial Finset

/-- f is a constant times a square. -/
def IsConstSq {F : Type*} [CommRing F] (f : F[X]) : Prop := ∃ (c : F) (r : F[X]), f = C c * r ^ 2

variable {F : Type*} [Field F] {f : F[X]}

theorem ne_zero_of_not_isConstSq (h : ¬IsConstSq f) : f ≠ 0 := fun e => h ⟨0, 0, by simp [e]⟩

theorem not_isConstSq_of_odd (h : Odd f.natDegree) : ¬IsConstSq f := by
  rintro ⟨c, r, rfl⟩
  by_cases hc : c = 0
  · simp [hc] at h
  · rw [natDegree_C_mul hc, natDegree_pow] at h
    exact Nat.not_odd_iff_even.2 (even_two_mul _) h

theorem not_isConstSq_of_simple_root {g : F[X]} {a : F} (h : g.eval a ≠ 0) :
    ¬IsConstSq ((X - C a) * g) := by
  rintro ⟨c, r, e⟩
  have h0 := congrArg (eval a) e
  have h1 := congrArg (fun f => eval a (derivative f)) e
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, eval_pow, derivative_mul,
    derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, add_zero, sq, eval_zero,
    zero_add] at h0 h1
  have : c * eval a r = 0 := by
    rcases mul_eq_zero.1 h0.symm with h | h
    · simp [h]
    · simp [mul_self_eq_zero.1 h]
  exact h (by linear_combination h1 + 2 * eval a (derivative r) * this)

/-- A square factor does not matter. -/
theorem IsConstSq.of_mul_sq {a : F[X]} (ha : a ≠ 0) (h : IsConstSq (f * a ^ 2)) : IsConstSq f := by
  obtain ⟨c, r, e⟩ := h
  by_cases hc : c = 0
  · exact ⟨0, 0, by simpa [hc, ha] using e⟩
  have hu : IsUnit (C c) := isUnit_C.2 (Ne.isUnit hc)
  have : a ^ 2 ∣ r ^ 2 := hu.dvd_mul_left.1 ⟨f, by rw [← e]; ring⟩
  obtain ⟨t, rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 this
  exact ⟨c, t, mul_right_cancel₀ (pow_ne_zero 2 ha) (by rw [e]; ring)⟩

theorem IsConstSq.of_isCoprime {a : F[X]} (h : IsConstSq (f * a)) (hc : IsCoprime f a) : IsConstSq f := by
  obtain ⟨c, r, e⟩ := h
  by_cases h0 : c = 0
  · rcases mul_eq_zero.1 (show f * a = 0 by simp [e, h0]) with rfl | rfl
    · exact ⟨0, 0, by simp⟩
    · obtain ⟨u, -, rfl⟩ := Polynomial.isUnit_iff.1 (isCoprime_zero_right.1 hc)
      exact ⟨u, 1, by simp⟩
  obtain ⟨t, u, ht⟩ := exists_associated_pow_of_mul_eq_pow' (a := f) (b := a * C c⁻¹) (c := r) (k := 2)
    (hc.mul_right (⟨0, C c, by rw [← C_mul, mul_inv_cancel₀ h0]; simp⟩)) (by
      rw [← mul_assoc, e, mul_right_comm, ← C_mul, mul_inv_cancel₀ h0, C_1, one_mul])
  obtain ⟨v, -, hv⟩ := Polynomial.isUnit_iff.1 u.isUnit
  exact ⟨v, t, by rw [← ht, hv, mul_comm]⟩

theorem not_isConstSq_C_mul {a : F} (ha : a ≠ 0) (h : ¬IsConstSq f) :
    ¬IsConstSq (C a * f) := by
  rintro ⟨c, r, e⟩
  refine h ⟨a⁻¹ * c, r, ?_⟩
  rw [map_mul, mul_assoc, ← e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]

theorem not_isConstSq_X_mul {g : F[X]} (h : g.eval 0 ≠ 0) : ¬IsConstSq (X * g) := by
  simpa using not_isConstSq_of_simple_root h

theorem isCoprime_X_sub_C {a : F} (h : f.eval a ≠ 0) : IsCoprime f (X - C a) :=
  ((irreducible_X_sub_C a).coprime_iff_not_dvd.2 fun hx => h (dvd_iff_isRoot.1 hx)).symm

/-- If f = c r^2, then r divides every combination of f and its derivative. So a combination of the
form X^m g, with g of less than half the degree of f, shows that f has no such form. -/
theorem not_isConstSq_of_combination {U V g : F[X]} {m : ℕ} (h0 : f.eval 0 ≠ 0) (hg : g ≠ 0)
    (hd : 2 * g.natDegree < f.natDegree) (h : U * f + V * derivative f = X ^ m * g) :
    ¬IsConstSq f := by
  rintro ⟨c, r, rfl⟩
  have hr : r ∣ X ^ m * g := by
    rw [← h]
    refine ⟨U * (C c * r) + V * (C c * (2 * derivative r)), ?_⟩
    simp only [sq, derivative_mul, derivative_C]
    ring
  have hc : IsCoprime r X := by simpa using isCoprime_X_sub_C (f := r) (a := 0) fun e => h0 (by simp [e])
  have h1 := natDegree_le_of_dvd (hc.pow_right.dvd_of_dvd_mul_left hr) hg
  have h2 : (C c * r ^ 2).natDegree ≤ 2 * r.natDegree :=
    (natDegree_C_mul_le _ _).trans natDegree_pow_le
  omega

theorem isCoprime_of_combination {g d U V : F[X]} {κ : F} (hκ : κ ≠ 0) (h : IsCoprime f d)
    (e : U * f + V * g = C κ * d) : IsCoprime f g := by
  rw [← isCoprime_mul_unit_left_right (isUnit_C.2 hκ.isUnit), ← e] at h
  exact h.of_mul_add_right_right.of_mul_right_right

theorem card_eval_eq_zero_le [Fintype F] [DecidableEq F] {d : ℕ} (hd : f.natDegree ≤ d) (hf : f ≠ 0) :
    #{z : F | f.eval z = 0} ≤ d := by
  refine le_trans (card_le_card (t := f.roots.toFinset) fun z hz => ?_) ?_
  · simpa [hf] using hz
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' f).trans hd)

end HashToGroup.Proof.Stepanov
