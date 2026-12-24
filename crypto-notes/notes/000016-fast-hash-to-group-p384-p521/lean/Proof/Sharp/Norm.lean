import Proof.Sharp.Form
import Proof.Sharp.Radicand

/-! # The product (x(P + Q) - c) (x(P - Q) - c) along the second point of the fourth-root map -/
namespace HashToGroup.Proof
open NistP Polynomial Stepanov

local notation "PC" => Polynomial.C

variable {C : Curve}

/-! ## The quadratic -/

def normTwo (u c : C.F) : C.F := (u - c) ^ 2
def normOne (u c : C.F) : C.F := -2 * ((u + c) * (u * c - 3) + 2 * C.b)
def normZero (u c : C.F) : C.F := (u * c + 3) ^ 2 - 4 * C.b * (u + c)

/-- For points P, Q with abscissas u, x this is (x(P + Q) - c) (x(P - Q) - c) (u - x)^2, a quadratic in x
that is symmetric in u, c and x. -/
def normAt (u c x : C.F) : C.F := normTwo u c * x ^ 2 + normOne u c * x + normZero u c

/-- The quadratic at x = A / D, with the denominator cleared. -/
noncomputable def normPoly (u c : C.F) (A D : C.F[X]) : C.F[X] :=
  PC (normTwo u c) * A ^ 2 + PC (normOne u c) * A * D + PC (normZero u c) * D ^ 2

theorem norm_disc (u c : C.F) :
    normOne u c ^ 2 - 4 * normTwo u c * normZero u c = 16 * g C u * g C c := by
  unfold normOne normTwo normZero g; ring

theorem natDegree_normPoly_le (u c : C.F) {A D : C.F[X]} {d : ℕ} (hA : A.natDegree ≤ d)
    (hD : D.natDegree ≤ d) : (normPoly u c A D).natDegree ≤ 2 * d := by
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
  · exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))
  · exact natDegree_mul_le.trans (by have := natDegree_C_mul_le (normOne u c) A; omega)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))

private theorem two_pow_ne (i : ℕ) : (2 : C.F) ^ i ≠ 0 := pow_ne_zero _ C.two_ne_zero'

private theorem disc_ne_zero (u c : C.F) : normOne u c ^ 2 - 4 * normTwo u c * normZero u c ≠ 0 := by
  rw [norm_disc, show (16 : C.F) = 2 ^ 4 by norm_num]
  exact mul_ne_zero (mul_ne_zero (two_pow_ne 4) (g_ne_zero u)) (g_ne_zero c)

/-- For u = c the quadratic is linear, and a simple pole of A / D at 0 gives a simple root. -/
private theorem not_isConstSq_self (c : C.F) {A E : C.F[X]} (hA : A.eval 0 ≠ 0) (hE : E.eval 0 ≠ 0) :
    ¬IsConstSq (normPoly c c A (X * E)) := by
  have e : normPoly c c A (X * E) = (PC (normOne c c) * A + PC (normZero c c) * (X * E)) * (X * E) := by
    simp only [normPoly, normTwo, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_zero]
    ring
  rw [e]
  refine not_isConstSq_linear (fun h => disc_ne_zero c c ?_) hA hE
  rw [h]; simp [normTwo]

namespace ConstsFourth
variable (k : ConstsFourth C)

/-! ## The abscissa of the second point -/

/-- The numerator of the abscissa, in z with z^2 = s (e true) or z^2 = -s. -/
noncomputable def secondNum (e : Bool) : C.F[X] :=
  if e then PC k.B * (X ^ 4 + 14 * X ^ 2 + 1)
  else PC k.B * (((1 + X ^ 2) ^ 2 - 16 * X ^ 2) * (1 + X ^ 2 + 4 * X) ^ 2 - PC k.K * X ^ 2 * (1 + X ^ 2) ^ 2)

/-- The denominator of the abscissa. -/
noncomputable def secondDen (_ : ConstsFourth C) (e : Bool) : C.F[X] :=
  if e then X * (1 + X) ^ 2 else 2 * X * ((1 - X) * (1 + X ^ 2 + 4 * X)) ^ 2

/-- The coordinates X and Z of the second point are the numerator and the denominator times a common
factor. -/
theorem second_coords (e : Bool) {s z : C.F} (r : C.F) (hz : z ^ 2 = if e then s else -s) :
    ∃ f, (k.second (e = true) s z r).1 = k.Binv * (k.secondNum e).eval z * f ∧
      (k.second (e = true) s z r).2.2 = k.Binv * (k.secondDen e).eval z * f ∧
      f = r * (if e then 1 + z else k.sqrt2 * (1 - z) * (1 + z ^ 2 + 4 * z)) := by
  refine ⟨_, ?_, ?_, rfl⟩ <;> cases e <;>
    simp only [second, secondNum, secondDen, Bool.false_eq_true, ite_false, ite_true, eval_mul, eval_add, eval_sub,
      eval_pow, eval_X, eval_C, eval_one, eval_ofNat] at hz ⊢
  · obtain rfl : s = -z ^ 2 := by linear_combination hz
    rw [← mul_assoc k.Binv, mul_comm k.Binv k.B, k.Binv_eq]; ring
  · subst hz
    rw [← mul_assoc k.Binv, mul_comm k.Binv k.B, k.Binv_eq]; ring
  · obtain rfl : s = -z ^ 2 := by linear_combination hz
    linear_combination k.Binv * z * ((1 - z) * (1 + z ^ 2 + 4 * z)) ^ 2
      * (r * (k.sqrt2 * (1 - z) * (1 + z ^ 2 + 4 * z))) * k.sqrt2_sq
  · ring

theorem natDegree_secondNum (e : Bool) : (k.secondNum e).natDegree = if e then 4 else 8 := by
  cases e <;> simp only [secondNum, Bool.false_eq_true, ite_false, ite_true, natDegree_C_mul k.B_ne_zero] <;>
    compute_degree!

theorem natDegree_secondDen_le (e : Bool) : (k.secondDen e).natDegree ≤ if e then 3 else 7 := by
  cases e <;> simp only [secondDen, Bool.false_eq_true, ite_false, ite_true] <;> compute_degree

private theorem eval_num_zero (e : Bool) : (k.secondNum e).eval 0 ≠ 0 := by
  cases e <;> simp [secondNum, k.B_ne_zero]

private theorem den_eq (e : Bool) : ∃ E : C.F[X], k.secondDen e = X * E ∧ E.eval 0 ≠ 0 := by
  cases e
  · exact ⟨2 * ((1 - X) * (1 + X ^ 2 + 4 * X)) ^ 2, by simp only [secondDen]; simp; ring,
      by simpa using C.two_ne_zero'⟩
  · exact ⟨(1 + X) ^ 2, rfl, by simp⟩

theorem K_mul : k.K * k.B ^ 2 = -3 := by
  rw [k.K_eq]; linear_combination -3 * (k.B * k.Binv + 1) * k.Binv_eq

private theorem six_B : 36 * k.B ^ 2 - 1 ≠ 0 := fun h =>
  mul_ne_zero C.three_ne_zero' (pow_ne_zero 2 k.toConsts.eta_ne_zero) (by
    rw [k.eta_sq, ← k.B_eq]; linear_combination -4 * h)

theorem second_isCoprime (e : Bool) : IsCoprime (k.secondNum e) (k.secondDen e) := by
  have hX : IsCoprime (k.secondNum e) X := by simpa using isCoprime_X_sub_C (k.eval_num_zero e)
  cases e
  · have h1 : IsCoprime (k.secondNum false) (1 - X) := by
      have := isCoprime_X_sub_C (f := k.secondNum false) (a := 1) fun h => by
        simp only [secondNum, Bool.false_eq_true, ite_false, eval_mul, eval_add, eval_sub, eval_pow, eval_X,
          eval_C, eval_one, eval_ofNat] at h
        refine mul_ne_zero (mul_ne_zero (two_pow_ne 2) C.three_ne_zero') k.six_B ?_
        linear_combination -k.B * h - 4 * k.K_mul
      simpa using this.neg_right
    have hK : -(2 ^ 4 * k.B * k.K) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (two_pow_ne 4) k.B_ne_zero)
      k.K_ne_zero)
    have hm : IsCoprime (k.secondNum false) (1 + X ^ 2 + 4 * X) := by
      have e : k.secondNum false = PC (-(2 ^ 4 * k.B * k.K)) * X ^ 4 + (1 + X ^ 2 + 4 * X) * (PC k.B *
          (((1 + X ^ 2) ^ 2 - 16 * X ^ 2) * (1 + X ^ 2 + 4 * X) - PC k.K * X ^ 2 * (1 + X ^ 2 - 4 * X))) := by
        simp only [secondNum, Bool.false_eq_true, ite_false, map_neg, map_mul, map_pow, map_ofNat]; ring
      have hx : IsCoprime (X : C.F[X]) (1 + X ^ 2 + 4 * X) := ⟨-(X + 4), 1, by ring⟩
      rw [e]
      exact (isCoprime_C_mul hK hx.pow_left).add_mul_left_left _
    have h2 : IsCoprime (k.secondNum false) 2 := by
      have := (isCoprime_C_mul C.two_ne_zero' (isCoprime_one_left (x := k.secondNum false))).symm
      rwa [mul_one, map_ofNat] at this
    exact (h2.mul_right hX).mul_right (h1.mul_right hm).pow_right
  · have h1 : IsCoprime (k.secondNum true) (1 + X) := by
      have := isCoprime_X_sub_C (f := k.secondNum true) (a := -1) fun h => by
        simp only [secondNum, ite_true, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one, eval_ofNat] at h
        exact mul_ne_zero k.B_ne_zero (two_pow_ne 4) (by linear_combination h)
      simpa [add_comm] using this
    exact hX.mul_right h1.pow_right

/-! ## Not a constant times a square -/

/-- The branch z^2 = -s has no exception. -/
theorem not_isConstSq_norm_false (u c : C.F) :
    ¬IsConstSq (normPoly u c (k.secondNum false) (k.secondDen false)) := by
  by_cases h : u = c
  · obtain ⟨E, e, hE⟩ := k.den_eq false
    rw [h, e]; exact not_isConstSq_self c (k.eval_num_zero _) hE
  have h2 : normTwo u c ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 h)
  have hc := k.second_isCoprime false
  have dR : (PC (2 * k.B) * ((X + 1) * (X ^ 4 - 4 * X ^ 3 + 18 * X ^ 2 - 4 * X + 1)) : C.F[X]).natDegree = 5 := by
    rw [natDegree_C_mul (mul_ne_zero C.two_ne_zero' k.B_ne_zero)]; compute_degree!
  refine not_isConstSq_quadForm
    (V := -((1 - X) * (1 + X ^ 2 + 4 * X)) * ((1 + X ^ 2 + 4 * X) ^ 3 + PC k.K * X ^ 2 * (1 + X ^ 2)))
    h2 (disc_ne_zero u c) hc
    ((k.natDegree_secondDen_le false).trans_lt (by rw [natDegree_secondNum]; decide))
    (ne_zero_of_natDegree_gt (n := 0) (by rw [dR]; decide)) (by rw [dR, natDegree_secondNum]; decide) ?_
    (IsCoprime.mul_right ?_ ?_)
  · simp only [secondNum, secondDen, Bool.false_eq_true, ite_false, derivative_mul, derivative_add,
      derivative_sub, derivative_pow, derivative_X, derivative_C, derivative_one, derivative_ofNat, map_mul,
      map_ofNat, Nat.cast_ofNat]
    ring
  · refine ((quadForm_isCoprime_den h2 hc).of_isCoprime_of_dvd_right ?_).neg_right
    exact ⟨2 * X * ((1 - X) * (1 + X ^ 2 + 4 * X)), by simp only [secondDen, Bool.false_eq_true, ite_false]; ring⟩
  · refine quadForm_isCoprime_of_cubic (a := -3) (b := (C.b : C.F)) h2 hc
      (fun x => g_ne_zero (C := C) x) ?_
    have e1 : (C.b : C.F) = -4 * k.K * k.B ^ 3 := by rw [← k.B_eq]; linear_combination 4 * k.B * k.K_mul
    refine ⟨PC k.B ^ 3 * (((1 + X ^ 2) ^ 2 - 16 * X ^ 2) ^ 3 - PC k.K * X ^ 2 * (1 + X ^ 2) ^ 4)
      * ((1 + X ^ 2 + 4 * X) ^ 3 + PC k.K * X ^ 2 * (1 + X ^ 2)), ?_⟩
    rw [e1, ← k.K_mul]
    simp only [secondNum, secondDen, Bool.false_eq_true, ite_false, map_mul, map_neg, map_pow, map_ofNat]
    ring

/-- The branch z^2 = s: the abscissa ramifies over 4B and -12B, which must not both be roots of the
quadratic. -/
theorem not_isConstSq_norm_true_of {u c : C.F}
    (hr : ¬(normAt u c (4 * k.B) = 0 ∧ normAt u c (-12 * k.B) = 0)) :
    ¬IsConstSq (normPoly u c (k.secondNum true) (k.secondDen true)) := by
  by_cases h : u = c
  · rw [h]; exact not_isConstSq_self c (k.eval_num_zero _) (by simp)
  have h2 : normTwo u c ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 h)
  have hc := k.second_isCoprime true
  have hD := (k.natDegree_secondDen_le true).trans_lt (show _ < (k.secondNum true).natDegree by
    rw [natDegree_secondNum]; decide)
  have hW : derivative (k.secondNum true) * k.secondDen true - k.secondNum true * derivative (k.secondDen true)
      = PC k.B * ((1 + X) * (X - 1) ^ 3 * (X ^ 2 + 6 * X + 1)) := by
    simp only [secondNum, secondDen, ite_true, derivative_mul, derivative_add, derivative_pow, derivative_X,
      derivative_C, derivative_one, derivative_ofNat, map_ofNat, Nat.cast_ofNat]
    ring
  have h1 : IsCoprime (quadForm (normTwo u c) (normOne u c) (normZero u c) (k.secondNum true)
      (k.secondDen true)) (1 + X) :=
    (quadForm_isCoprime_den h2 hc).of_isCoprime_of_dvd_right ⟨X * (1 + X), by simp only [secondDen, ite_true]; ring⟩
  rcases not_and_or.1 hr with h4 | h4
  · have dR : (PC k.B * (X ^ 2 + 6 * X + 1) : C.F[X]).natDegree = 2 := by
      rw [natDegree_C_mul k.B_ne_zero]; compute_degree!
    refine not_isConstSq_quadForm (V := (1 + X) * (X - 1) ^ 3) h2 (disc_ne_zero u c) hc hD
      (ne_zero_of_natDegree_gt (n := 0) (by rw [dR]; decide)) (by rw [dR, natDegree_secondNum]; decide)
      (by rw [hW]; ring) (h1.mul_right (IsCoprime.pow_right ?_))
    refine quadForm_isCoprime_of_value (S := PC k.B * (X - 1) ^ 3) hc ?_ h4
    simp only [secondNum, secondDen, ite_true, map_mul, map_ofNat]; ring
  · have dR : (PC k.B * (X - 1) ^ 3 : C.F[X]).natDegree = 3 := by
      rw [natDegree_C_mul k.B_ne_zero]; compute_degree!
    refine not_isConstSq_quadForm (V := (1 + X) * (X ^ 2 + 6 * X + 1)) h2 (disc_ne_zero u c) hc hD
      (ne_zero_of_natDegree_gt (n := 0) (by rw [dR]; decide)) (by rw [dR, natDegree_secondNum]; decide)
      (by rw [hW]; ring) (h1.mul_right ?_)
    refine quadForm_isCoprime_of_value (S := PC k.B * (X ^ 2 + 6 * X + 1)) hc ?_ h4
    simp only [secondNum, secondDen, ite_true, map_mul, map_neg, map_ofNat]; ring

/-- This relation between b and x0 would give the cubic a root. -/
private theorem relation_ne :
    27 * (C.b : C.F) ^ 3 * k.x0 + 1350 * C.b * k.x0 ≠ C.b ^ 6 - 8 * C.b ^ 4 + 502 * C.b ^ 2 - 486 := fun h => by
  have h18 : (18 : C.F) ≠ 0 := fun e =>
    mul_ne_zero C.two_ne_zero' (pow_ne_zero 2 C.three_ne_zero') (by linear_combination e)
  have h23 : (23 : C.F) ≠ 0 := fun e => by
    have := (Nat.prime_dvd_prime_iff_eq C.p_prime (by decide)).1
      ((ZMod.natCast_eq_zero_iff 23 C.p).1 (by exact_mod_cast e))
    have := k.p_mod
    omega
  have hq := k.toConsts.conic
  rw [show k.eta = C.b - 2 * k.x0 by linear_combination k.x0_eq] at hq
  have root {n N : C.F} (hn : n ≠ 0) : N ^ 3 - 3 * N * n ^ 2 + C.b * n ^ 3 ≠ 0 := fun e =>
    g_ne_zero (N / n) (by rw [g]; field_simp; linear_combination e)
  generalize (C.b : C.F) = b at *
  have : (b ^ 6 - 62 * b ^ 4 + 1204 * b ^ 2 - 972) * (b ^ 6 + 19 * b ^ 4 + 151 * b ^ 2 - 243) = 0 :=
    mul_left_cancel₀ C.three_ne_zero' (by
      linear_combination (27 * b ^ 3 + 1350 * b) ^ 2 * hq - (3 * ((27 * b ^ 3 + 1350 * b) * k.x0
        + (b ^ 6 - 8 * b ^ 4 + 502 * b ^ 2 - 486)) - 3 * b * (27 * b ^ 3 + 1350 * b)) * h)
  rcases mul_eq_zero.1 this with e | e
  · exact root (N := -b ^ 5 + 55 * b ^ 3 - 888 * b) (mul_ne_zero h18 h23) (by
      linear_combination -b * (b ^ 8 - 103 * b ^ 6 + 4149 * b ^ 4 - 77193 * b ^ 2 + 542754) * e)
  · exact root (N := b ^ 3 + 5 * b) h18 (by linear_combination b * (b - 2) * (b + 2) * e)

/-- For c = x0, 4B and -12B are never both roots. -/
theorem not_both_roots (u : C.F) :
    ¬(normAt u k.x0 (4 * k.B) = 0 ∧ normAt u k.x0 (-12 * k.B) = 0) := by
  rintro ⟨h1, h2⟩
  have sym (x : C.F) : normAt u k.x0 x = normAt x k.x0 u := by unfold normAt normTwo normOne normZero; ring
  rw [sym] at h1 h2
  have hr := resultant_eq_zero h1 h2
  have hq : 3 * k.x0 ^ 2 - 36 * k.B * k.x0 + 144 * k.B ^ 2 - 1 = 0 := by
    have := k.toConsts.conic
    rw [show k.eta = 12 * k.B - 2 * k.x0 by rw [k.B_eq]; linear_combination k.x0_eq] at this
    linear_combination this
  have h := k.relation_ne
  unfold normTwo normOne normZero at hr
  rw [← k.B_eq] at h hr
  have f1 : 144 * k.B ^ 2 - 12 * k.B * k.x0 + k.x0 ^ 2 - 3 ≠ 0 := fun e =>
    mul_ne_zero (two_pow_ne 3) k.six_B (by linear_combination 3 * e - hq)
  have f2 : 2304 * k.B ^ 4 + 384 * k.B ^ 3 * k.x0 ^ 3 + 576 * k.B ^ 3 * k.x0 + 16 * k.B ^ 2 * k.x0 ^ 6
      + 48 * k.B ^ 2 * k.x0 ^ 4 + 720 * k.B ^ 2 * k.x0 ^ 2 - 24 * k.B * k.x0 ^ 5 - 36 * k.B * k.x0 ^ 3
      + 9 * k.x0 ^ 4 - 27 * k.x0 ^ 2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (two_pow_ne 12) (pow_ne_zero 2 k.B_ne_zero)) f1)
    linear_combination hr
  refine mul_ne_zero (mul_ne_zero (two_pow_ne 2) k.six_B) (sub_ne_zero.2 h) ?_
  linear_combination 243 * f2 - 9 * (331776 * k.B ^ 6 - 25344 * k.B ^ 4 + 144 * k.B ^ 2 * k.x0 ^ 4
    + 8800 * k.B ^ 2 + k.x0 ^ 3 * (1728 * k.B ^ 3 - 216 * k.B)
    + k.x0 ^ 2 * (13824 * k.B ^ 4 - 2112 * k.B ^ 2 + 81)
    + k.x0 * (82944 * k.B ^ 5 - 10944 * k.B ^ 3 + 576 * k.B) - 216) * hq

theorem not_isConstSq_norm_true (u : C.F) :
    ¬IsConstSq (normPoly u k.x0 (k.secondNum true) (k.secondDen true)) :=
  k.not_isConstSq_norm_true_of (k.not_both_roots u)

/-- For the point at infinity: (A - c D) D has a simple root at 0. -/
theorem not_isConstSq_identity (e : Bool) (c : C.F) :
    ¬IsConstSq ((k.secondNum e - PC c * k.secondDen e) * k.secondDen e) := by
  obtain ⟨E, h, hE⟩ := k.den_eq e
  have := not_isConstSq_linear (s := 1) (t := -c) one_ne_zero (k.eval_num_zero e) hE
  rwa [← h, map_one, one_mul, map_neg, neg_mul, ← sub_eq_add_neg] at this

end ConstsFourth

end HashToGroup.Proof
