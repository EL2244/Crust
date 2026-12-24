import Proof.Sharp.Pairs
import Proof.FourthRoot.Inverse

/-! # The fourth-root map: the number of pairs with equal abscissa -/
namespace HashToGroup.Proof
open NistP Finset Stepanov
open Polynomial hiding C
open scoped Classical

variable {C : Curve}

namespace ConstsFourth
variable (k : ConstsFourth C)

/-- The quartic in y with parameter c. -/
def quartic (c y : C.F) : C.F := y ^ 4 - 8 * y ^ 3 - k.K * (y - 4) ^ 2 - c * (y - 6) * y ^ 2

/-- Two distinct roots of one quartic, both of the form z + 1/z + 4, with B c / 2 the abscissa of a point. -/
def IsPair (y y' : C.F) : Prop :=
  y ≠ y' ∧ IsSquare ((y - 6) * (y - 2)) ∧ IsSquare ((y' - 6) * (y' - 2)) ∧
    ∃ c, k.quartic c y = 0 ∧ k.quartic c y' = 0 ∧ IsSquare (2 * k.B * (c ^ 3 + 4 * k.K * c - 32 * k.K))

namespace Pairs

/-- The coordinates of a pair on the cubic curve. -/
def x (y y' : C.F) : C.F := 8 * k.K * ((y - 6) * (y' - 6)) / (y * y') ^ 2
def w (y y' : C.F) : C.F := -(y * y' * x k y y' * (x k y y' + 18) + 4 * k.K * x k y y') / (2 ^ 2 * 3)

variable {k} {c y y' : C.F}

private theorem root_ne (e : k.quartic c y = 0) : y ≠ 0 ∧ y - 6 ≠ 0 := by
  unfold quartic at e
  constructor
  · rintro rfl
    exact mul_ne_zero (pow_ne_zero 4 C.two_ne_zero') k.K_ne_zero (by linear_combination -e)
  · intro h
    obtain rfl : y = 6 := by linear_combination h
    exact mul_ne_zero (pow_ne_zero 2 C.two_ne_zero') k.K_add_108_ne_zero (by linear_combination -e)

private theorem x_mul (e : k.quartic c y = 0) (e' : k.quartic c y' = 0) :
    x k y y' * (y * y') ^ 2 = 8 * k.K * ((y - 6) * (y' - 6)) :=
  div_mul_cancel₀ _ (pow_ne_zero 2 (mul_ne_zero (root_ne e).1 (root_ne e').1))

private theorem x_ne (e : k.quartic c y = 0) (e' : k.quartic c y' = 0) : x k y y' ≠ 0 := fun h =>
  mul_ne_zero (mul_ne_zero (pow_ne_zero 3 C.two_ne_zero') k.K_ne_zero)
    (mul_ne_zero (root_ne e).2 (root_ne e').2) (by linear_combination -x_mul e e' + (y * y') ^ 2 * h)

/-- The relation between x, y y' and (y - 6) (y' - 6). -/
private theorem rel (hne : y ≠ y') (e : k.quartic c y = 0) (e' : k.quartic c y' = 0) :
    (x k y y' + 18) * ((y - 6) * (y' - 6)) + x k y y' * (y * y') + 2 * (k.K + 108 - 18 * x k y y') = 0 := by
  have hx := x_mul e e'
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.2 hne)
    (pow_ne_zero 2 (mul_ne_zero (root_ne e).1 (root_ne e').1)))
  unfold quartic at e e'
  linear_combination 18 * (y' - 6) * y' ^ 2 * e - 18 * (y - 6) * y ^ 2 * e'
    + (y - y') * ((y - 6) * (y' - 6) + y * y' - 36) * hx

private theorem rel' (hne : y ≠ y') (e : k.quartic c y = 0) (e' : k.quartic c y' = 0) :
    x k y y' * (x k y y' + 18) * (y * y') ^ 2 + 8 * k.K * x k y y' * (y * y')
      + 16 * k.K * (k.K + 108 - 18 * x k y y') = 0 := by
  linear_combination 8 * k.K * rel hne e e' + (x k y y' + 18) * x_mul e e'

private theorem w_mul (k : ConstsFourth C) (y y' : C.F) : 12 * w k y y' = -(y * y' * x k y y' * (x k y y' + 18) + 4 * k.K * x k y y') := by
  have := C.two_ne_zero'
  have := C.three_ne_zero'
  unfold w
  field_simp
  ring

private theorem on_curve (hne : y ≠ y') (e : k.quartic c y = 0) (e' : k.quartic c y' = 0) :
    w k y y' ^ 2 = (f k).eval (x k y y') := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 C.two_ne_zero') C.three_ne_zero'))
  simp only [f, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  linear_combination (12 * w k y y' - (y * y' * x k y y' * (x k y y' + 18) + 4 * k.K * x k y y')) * w_mul k y y'
    + x k y y' * (x k y y' + 18) * rel' hne e e'

private theorem val_sum (hne : y ≠ y') (e : k.quartic c y = 0) (e' : k.quartic c y' = 0) :
    (sum k).re.eval (x k y y') + (sum k).im.eval (x k y y') * w k y y'
      = x k y y' * (x k y y' + 18) ^ 2 * (y + y') := by
  apply mul_left_cancel₀ (mul_ne_zero C.two_ne_zero' C.three_ne_zero')
  simp only [sum, eval_add, eval_sub, eval_mul, eval_neg, eval_X, eval_C, eval_ofNat]
  linear_combination -2 * (x k y y' + 9) * w_mul k y y' + x k y y' * (x k y y' + 18) * rel hne e e'

/-- A pair gives a point of the double cover at which the three functions are nonzero squares. -/
private theorem exists_point (hp : k.IsPair y y') (hs : (side k).eval (x k y y') ≠ 0) :
    ∃ t : TowerPt (h k), (quadraticChar C.F (t.eval (u k)) = 1 ∧ quadraticChar C.F (t.1.1.eval (φ k)) = 1 ∧
      quadraticChar C.F (t.1.1.eval (ψ k)) = 1) ∧
      (t.1.1.1, t.1.2) = ((x k y y', w k y y'), x k y y' * (x k y y' + 18) ^ 2 * (y - y')) := by
  obtain ⟨hne, sq, sq', c, e, e', hg⟩ := hp
  have two := C.two_ne_zero'
  have hK := k.K_ne_zero
  have hY := mul_ne_zero (root_ne e).1 (root_ne e').1
  have hx := x_ne e e'
  have hw := w_mul k y y'
  have hc := on_curve hne e e'
  have r := rel' hne e e'
  have vs := val_sum hne e e'
  have hcY : c * (y * y') ^ 2 = (y + y' - 8) * (y * y') ^ 2 - 8 * k.K * (y * y' - 2 * (y + y')) := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hne)
    unfold quartic at e e'
    linear_combination -y' ^ 2 * e + y ^ 2 * e'
  generalize x k y y' = x at *
  generalize w k y y' = w at *
  simp only [side, eval_mul, mul_ne_zero_iff] at hs
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := hs
  have s2' : x + 18 ≠ 0 := by simpa using s2
  have hd : x * (x + 18) ^ 2 ≠ 0 := mul_ne_zero hx (pow_ne_zero 2 s2')
  have hw0 : w ≠ 0 := fun h => mul_ne_zero (mul_ne_zero (mul_ne_zero two hK) hx) s1 (by
    rw [h, f, eval_mul, eval_mul, eval_mul, eval_X, eval_C, eval_ofNat] at hc
    linear_combination -hc)
  have ι' (a : C.F[X]) : evalAt hc (ι k a) = a.eval x := by simp [evalAt_apply]
  have vd : (d (C := C)).eval x = x * (x + 18) ^ 2 := by simp [d]
  have vε : (ε k).eval x = k.K + 108 - 18 * x := by simp [ε]
  replace vs : evalAt hc (sum k) = x * (x + 18) ^ 2 * (y + y') := vs
  have vp : 4 * evalAt hc (prod k) = -(y * y' * x * (x + 18)) := by
    simp only [evalAt_apply, prod, eval_mul, eval_X, eval_C, eval_ofNat]
    linear_combination hw
  have vi : y * y' * evalAt hc (inv k) = 4 * k.K * (ε k).eval x := by
    apply mul_left_cancel₀ (pow_ne_zero 2 two)
    simp only [evalAt_apply, inv, eval_mul, eval_neg, eval_X, eval_C, eval_ofNat, vε]
    linear_combination y * y' * hw - r
  have vh : (x * (x + 18) ^ 2 * (y - y')) ^ 2 = evalAt hc (h k) := by
    simp only [h, map_add, map_mul, map_pow, ι', vs, eval_mul, eval_add, eval_X, eval_ofNat, vd]
    linear_combination -4 * x * (x + 18) ^ 3 * vp
  have vc : evalAt hc (Pairs.c k) = c * (k.K * (x * (x + 18) ^ 2) * (ε k).eval x ^ 2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hY)
    simp only [Pairs.c, map_add, map_sub, map_mul, map_pow, ι', vs, eval_mul, eval_pow, eval_C, eval_ofNat, vd]
    linear_combination -k.K * (x * (x + 18) ^ 2) * (ε k).eval x ^ 2 * hcY
      + x * (x + 18) ^ 2 * ((y + y') * (y * y' * evalAt hc (inv k) + 4 * k.K * (ε k).eval x)
        - 2 * k.K * (ε k).eval x * (y * y')) * vi
  have vu : extEval (evalAt hc) vh (u k) = (y - 6) * (y - 2) * (2 * (x * (x + 18) ^ 2)) ^ 2 := by
    simp only [extEval_apply, u, map_add, map_sub, map_mul, map_pow, map_ofNat, ι', vs, ← vh, eval_mul,
      eval_pow, eval_ofNat, vd]
    ring
  have vn : evalAt hc (u k).norm = (y - 6) * (y - 2) * ((y' - 6) * (y' - 2)) * (2 * (x * (x + 18) ^ 2)) ^ 4 := by
    simp only [norm_eq, u, map_add, map_sub, map_mul, map_pow, map_ofNat, ι', vs, ← vh, eval_mul,
      eval_pow, eval_ofNat, vd]
    ring
  have p0 : evalAt hc (prod k) ≠ 0 := fun h =>
    mul_ne_zero (mul_ne_zero hY hx) s2' (by linear_combination vp - 4 * h)
  have φ0 : evalAt hc (h4 k) ≠ 0 := left_ne_zero_of_mul (by
    rw [← eval_norm, norm_h4, eval_mul, eval_mul, eval_pow, eval_X]
    exact mul_ne_zero (mul_ne_zero hx s4) (pow_ne_zero 2 s2))
  have i1 := congrArg (evalAt hc) (norm_u k)
  have i2 := congrArg (evalAt hc) (cubic_c k)
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, ι', vn, vc, eval_mul, eval_pow, eval_C,
    eval_ofNat, vd] at i1 i2
  have m0 := mul_ne_zero (mul_ne_zero (show (8 : C.F) ≠ 0 by
    have := pow_ne_zero 3 two; norm_num at this; exact this) hd) p0
  have u0 : (y - 6) * (y - 2) ≠ 0 := fun h => mul_ne_zero (pow_ne_zero 2 m0) φ0 (by rw [← i1, h]; ring)
  have vψ : evalAt hc (ψ k) * evalAt hc (m k) ^ 2 = 2 * k.B * (c ^ 3 + 4 * k.K * c - 32 * k.K)
      * (x ^ 2 * (x + 18) ^ 3 * (ε k).eval x ^ 3) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hK)
    simp only [ψ, map_mul, ι', eval_mul, eval_X, eval_C]
    linear_combination -k.B * x * i2
  have a0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 3 s2')) (pow_ne_zero 3 s3)
  have ψ0 := vψ ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero two k.B_ne_zero) (k.cubic_ne_zero c)) (pow_ne_zero 2 a0)
  refine ⟨⟨(⟨(x, w), hw0, hc⟩, _), mul_ne_zero hd (sub_ne_zero.2 hne), vh⟩, ⟨?_, ?_, ?_⟩, rfl⟩
  · change quadraticChar C.F (extEval (evalAt hc) vh (u k)) = 1
    rw [vu, quadraticChar_one_iff_isSquare (mul_ne_zero u0 (pow_ne_zero 2 (mul_ne_zero two hd))),
      isSquare_mul_sq_iff (mul_ne_zero two hd)]
    exact sq
  · change quadraticChar C.F (evalAt hc (φ k)) = 1
    rw [φ, map_mul, ι', eval_C, quadraticChar_one_iff_isSquare (mul_ne_zero hK φ0), ← isSquare_mul_sq_iff m0,
      mul_assoc, mul_comm (evalAt hc (h4 k)), ← i1, ← mul_assoc]
    exact (IsSquare.mul_self _).mul ((sq.mul sq').mul ((show Even 4 by decide).isSquare_pow _))
  · change quadraticChar C.F (evalAt hc (ψ k)) = 1
    rw [quadraticChar_one_iff_isSquare (left_ne_zero_of_mul ψ0),
      ← isSquare_mul_sq_iff (pow_ne_zero_iff two_ne_zero |>.1 (right_ne_zero_of_mul ψ0)), vψ,
      isSquare_mul_sq_iff a0]
    exact hg

private theorem card_main : #{q : C.F × C.F | k.IsPair q.1 q.2 ∧ (side k).eval (x k q.1 q.2) ≠ 0}
    ≤ #{t : TowerPt (h k) | quadraticChar C.F (t.eval (u k)) = 1 ∧
      quadraticChar C.F (t.1.1.eval (φ k)) = 1 ∧ quadraticChar C.F (t.1.1.eval (ψ k)) = 1} := by
  refine le_trans (card_le_card_of_injOn
    (fun q => ((x k q.1 q.2, w k q.1 q.2), x k q.1 q.2 * (x k q.1 q.2 + 18) ^ 2 * (q.1 - q.2))) ?_ ?_)
    (card_image_le (f := fun t => (t.1.1.1, t.1.2)))
  · intro q hq
    obtain ⟨t, h1, h2⟩ := exists_point (mem_filter.1 hq).2.1 (mem_filter.1 hq).2.2
    exact mem_coe.2 (mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ _, h1⟩, h2⟩)
  · rintro ⟨y, y'⟩ hq ⟨z, z'⟩ hr e
    obtain ⟨⟨hne, -, -, c, e1, e2, -⟩, hs⟩ := (mem_filter.1 hq).2
    obtain ⟨⟨hne', -, -, c', e3, e4, -⟩, -⟩ := (mem_filter.1 hr).2
    simp only [Prod.mk.injEq] at e hs ⊢
    have v1 := val_sum hne e1 e2
    have v2 := val_sum hne' e3 e4
    have h18 : x k y y' + 18 ≠ 0 := fun h => hs (by simp [side, h])
    have hd := mul_ne_zero C.two_ne_zero' (mul_ne_zero (x_ne e1 e2) (pow_ne_zero 2 h18))
    obtain ⟨⟨a, b⟩, d⟩ := e
    rw [← a, ← b, v1] at v2
    rw [← a] at d
    exact ⟨mul_left_cancel₀ hd (by linear_combination v2 + d), mul_left_cancel₀ hd (by linear_combination v2 - d)⟩

private theorem card_quadratic_le {a b c : C.F} (h : b ≠ 0) : #{t : C.F | a * t ^ 2 + b * t + c = 0} ≤ 2 := by
  have := card_eval_eq_zero_le (f := Polynomial.C a * X ^ 2 + Polynomial.C b * X + Polynomial.C c)
    natDegree_quadratic_le fun e => h (by simpa using congrArg (coeff · 1) e)
  simpa using this

/-- At most four pairs have a given x. -/
private theorem card_fibre (a : C.F) : #{q : C.F × C.F | k.IsPair q.1 q.2 ∧ x k q.1 q.2 = a} ≤ 2 * 2 := by
  rcases ({q : C.F × C.F | k.IsPair q.1 q.2 ∧ x k q.1 q.2 = a} : Finset _).eq_empty_or_nonempty with e | ⟨q, hq⟩
  · simp [e]
  obtain ⟨⟨-, -, -, c, e1, e2, -⟩, e⟩ := (mem_filter.1 hq).2
  have h8 := mul_ne_zero (pow_ne_zero 3 C.two_ne_zero') k.K_ne_zero
  refine (card_le_mul_card_image_of_maps_to (f := fun q => q.1 * q.2)
    (t := {t | a * (a + 18) * t ^ 2 + 2 ^ 3 * k.K * a * t + 16 * k.K * (k.K + 108 - 18 * a) = 0})
    (fun q hq => ?_) 2 fun Y _ => ?_).trans
    (Nat.mul_le_mul_left 2 (card_quadratic_le (mul_ne_zero h8 (e ▸ x_ne e1 e2))))
  · obtain ⟨⟨hne, -, -, c, e1, e2, -⟩, rfl⟩ := (mem_filter.1 hq).2
    exact mem_filter.2 ⟨mem_univ _, by linear_combination rel' hne e1 e2⟩
  · refine le_trans (card_le_card_of_injOn Prod.fst (fun q hq => ?_) fun q hq r hr e => ?_)
      (card_eval_eq_zero_le (f := Polynomial.C (2 ^ 3 * k.K * (2 * 3)) * X ^ 2
        + Polynomial.C (a * Y ^ 2 - 8 * k.K * (Y + 36)) * X + Polynomial.C (48 * k.K * Y))
        natDegree_quadratic_le fun e => mul_ne_zero h8 (mul_ne_zero C.two_ne_zero' C.three_ne_zero')
          (by simpa [coeff_X, coeff_C, -mul_eq_zero, -map_mul, -map_sub] using congrArg (coeff · 2) e))
    · obtain ⟨h1, h2⟩ := mem_filter.1 hq
      obtain ⟨⟨-, -, -, c, e3, e4, -⟩, h3⟩ := (mem_filter.1 h1).2
      rw [← h2, ← h3]
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      linear_combination q.1 * x_mul e3 e4
    · obtain ⟨hq, h1⟩ := mem_filter.1 hq
      obtain ⟨⟨-, -, -, c, e1, -⟩, -⟩ := (mem_filter.1 hq).2
      exact Prod.ext e (mul_left_cancel₀ (root_ne e1).1 (by rw [h1, e, (mem_filter.1 hr).2]))

end Pairs

open Pairs in
/-- There are at most p / 8 + O(sqrt p) pairs. -/
theorem card_isPair_le : 8 * (#{q : C.F × C.F | k.IsPair q.1 q.2} : ℝ) ≤ C.p + 8272 * √(C.p : ℝ) + 224 := by
  have h0 : #{a | (side k).eval a = 0} ≤ 7 := card_eval_eq_zero_le (by unfold side ε n4; compute_degree)
    (side_ne_zero k)
  have h1 : #{q : C.F × C.F | k.IsPair q.1 q.2 ∧ ¬(side k).eval (x k q.1 q.2) ≠ 0} ≤ 2 * 2 * 7 :=
    (card_le_mul_card_image_of_maps_to (f := fun q => x k q.1 q.2) (t := {a | (side k).eval a = 0})
      (fun q hq => by simpa using (mem_filter.1 hq).2.2) _ fun a _ =>
        (card_le_card fun q hq => by
          simp only [mem_filter, mem_univ, true_and] at hq ⊢
          exact ⟨hq.1.1, hq.2⟩).trans (card_fibre a)).trans (Nat.mul_le_mul_left _ h0)
  have h2 := card_filter_add_card_filter_not (s := ({q : C.F × C.F | k.IsPair q.1 q.2} : Finset _))
    fun q => (side k).eval (x k q.1 q.2) ≠ 0
  rw [filter_filter, filter_filter] at h2
  have h3 := (Nat.cast_le (α := ℝ)).2 (h2.ge.trans (add_le_add card_main h1))
  push_cast at h3
  linarith [card_le k]

end ConstsFourth
end HashToGroup.Proof
