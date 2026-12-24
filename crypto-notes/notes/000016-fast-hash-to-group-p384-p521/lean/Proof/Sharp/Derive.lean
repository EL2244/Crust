import Proof.Hasse
import Proof.Stepanov.Poly
import Mathlib.NumberTheory.JacobiSum.Basic

/-! # DERIVE on field elements: the distance from uniform is |trace| / 4p up to O(1 / p) -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

local notation "χ" => quadraticChar (Curve.F _)

/-- A sum over the finite points of a function of the abscissa. -/
theorem sum_points (f : C.F → ℤ) :
    ∑ P ∈ univ.erase (0 : C.Point), f (xOf P) = ∑ x, (1 + χ (g C x)) * f x := by
  rw [← sum_fiberwise (g := xOf)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl (g := fun _ => f x) fun P hP => by rw [(mem_filter.1 hP).2], sum_const, nsmul_eq_mul]
  congr 1
  have : (univ.erase (0 : C.Point)).filter (fun P => xOf P = x)
      = ({P | P ≠ 0 ∧ xOf P = x} : Finset C.Point) := by ext P; simp
  rw [this, card_xOf]
  split_ifs with h
  · rw [(quadraticChar_one_iff_isSquare (g_ne_zero x)).2 h]; rfl
  · rw [quadraticChar_neg_one_iff_not_isSquare.2 h]; rfl

namespace Consts
variable (k : Consts C)

/-- The quadratic character of x(P) - x0: 1 if the direct source of P lies in the total branch. -/
noncomputable def signDirect (P : C.Point) : ℤ := χ (xOf P - k.x0)

/-- The quadratic character of x1 - x(P): 1 if the other source of P lies in the total branch. -/
noncomputable def signOther (P : C.Point) : ℤ := χ (k.x1 - xOf P)

/-- The character sum of (x - x0) (x1 - x) g(x). -/
noncomputable def crossSum : ℤ := ∑ x, χ ((x - k.x0) * (k.x1 - x) * g C x)

private theorem sum_chi_sub (c : C.F) : ∑ P ∈ univ.erase (0 : C.Point), χ (xOf P - c)
    = ∑ x, χ ((x - c) * g C x) := by
  have z : ∑ x : C.F, χ (x - c) = 0 :=
    (Equiv.sum_comp (Equiv.subRight c) _).trans (quadraticChar_sum_zero ringChar_ne_two)
  rw [sum_points fun x => χ (x - c)]
  simp only [add_mul, one_mul, sum_add_distrib, z, zero_add, map_mul, mul_comm (χ (g C _))]

theorem sum_signDirect : ∑ P ∈ univ.erase (0 : C.Point), k.signDirect P = trace C - 1 :=
  (sum_chi_sub k.x0).trans k.sum_chi_x0

theorem sum_signOther : ∑ P ∈ univ.erase (0 : C.Point), k.signOther P = trace C + 1 := by
  have e (P : C.Point) : k.signOther P = -χ (xOf P - k.x1) := by
    rw [signOther, ← neg_sub (xOf P), ← neg_one_mul (xOf P - _), map_mul, chi_neg_one, neg_one_mul]
  simp only [e, sum_neg_distrib, sum_chi_sub, k.sum_chi_x1]
  ring

theorem sum_sign_mul :
    ∑ P ∈ univ.erase (0 : C.Point), k.signDirect P * k.signOther P = 1 + k.crossSum := by
  have j := jacobiSum_nontrivial_inv (quadraticChar_ne_one (F := C.F) ringChar_ne_two)
  rw [(quadraticChar_isQuadratic C.F).inv, chi_neg_one, jacobiSum] at j
  have h : ∑ x, χ (x - k.x0) * χ (k.x1 - x) = 1 := by
    rw [← k.bijective_direct.sum_comp, ← neg_neg (1 : ℤ), ← j]
    refine sum_congr rfl fun W _ => ?_
    rw [add_sub_cancel_left, show k.x1 - (k.x0 + k.eta * W) = k.eta * (1 - W) by unfold x1; ring, map_mul,
      map_mul, k.chi_eta, one_mul, one_mul]
  unfold signDirect signOther crossSum
  rw [sum_points fun x => χ (x - k.x0) * χ (k.x1 - x)]
  simp only [add_mul, one_mul, sum_add_distrib, h, map_mul, mul_comm (χ (g C _))]

open Polynomial in
theorem abs_crossSum_le : |(k.crossSum : ℝ)| ≤ 36 * √(C.p : ℝ) := by
  have d : ((X - Polynomial.C k.x0) * (Polynomial.C k.x1 - X)
      * (X ^ 3 + Polynomial.C (-3) * X + Polynomial.C (C.b : C.F)) : C.F[X]).natDegree = 5 := by
    compute_degree!
  have := Stepanov.abs_sum_chi_le (p := C.p) (by have := C.three_lt_p; omega)
    (Stepanov.not_isConstSq_of_odd (by rw [d]; decide))
  rw [d] at this
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C] at this
  exact this.trans_eq (by norm_num)

/-! ## The two signs of a point -/

private theorem sign_cases {a : C.F} (h : a ≠ 0) : IsSquare a ∧ χ a = 1 ∨ ¬IsSquare a ∧ χ a = -1 := by
  by_cases e : IsSquare a
  · exact .inl ⟨e, (quadraticChar_one_iff_isSquare h).2 e⟩
  · exact .inr ⟨e, quadraticChar_neg_one_iff_not_isSquare.2 e⟩

theorem isSquare_direct (x : C.F) : IsSquare ((x - k.x0) / k.eta) ↔ IsSquare (x - k.x0) :=
  ⟨fun h => by simpa [k.eta_ne_zero] using h.mul k.eta_isSquare, fun h => h.div k.eta_isSquare⟩

theorem isSquare_other (x : C.F) : IsSquare (k.eta / (k.x1 - x)) ↔ IsSquare (k.x1 - x) :=
  ⟨fun h => by simpa [k.eta_ne_zero] using k.eta_isSquare.div h, fun h => k.eta_isSquare.div h⟩

theorem signDirect_cases {P : C.Point} (hx : xOf P ≠ k.x0) : k.signDirect P = 1 ∨ k.signDirect P = -1 :=
  quadraticChar_dichotomy (sub_ne_zero.2 hx)

theorem signOther_cases {P : C.Point} (h : P ≠ 0) : k.signOther P = 1 ∨ k.signOther P = -1 :=
  quadraticChar_dichotomy (sub_ne_zero.2 (k.x_ne_x1 h).symm)

theorem signs_x0 {P : C.Point} (hx : xOf P = k.x0) : k.signDirect P = 0 ∧ k.signOther P = 1 := by
  unfold signDirect signOther x1
  rw [hx, sub_self, add_sub_cancel_left, k.chi_eta]
  exact ⟨MulChar.map_zero _, rfl⟩

/-- Off the two points above x0 the number of preimages is p - 1 + trace + trace (a + b) / 2 + d, with a, b
the two signs and d in {0, 1, 2}. -/
theorem fibre_eq_signs {P : C.Point} (h : P ≠ 0) (hx : xOf P ≠ k.x0) : ∃ d : ℤ, 0 ≤ d ∧ d ≤ 2 ∧
    2 * (fibre k.mapCore P : ℤ)
      = 2 * (C.p - 1 + trace C + d) + trace C * (k.signDirect P + k.signOther P) := by
  have hb := k.bad_eq
  have := C.p_mod_four
  have h0 := sub_ne_zero.2 hx
  refine ⟨fibre k.mapCore P - (C.p - 1 + trace C) - trace C * ((k.signDirect P + k.signOther P) / 2), ?_⟩
  rw [k.fibre_mapCore h]
  simp only [direct, other, signDirect, signOther, ite_eq_right (div_ne_zero h0 k.eta_ne_zero), isSquare_direct,
    isSquare_other]
  rcases sign_cases h0 with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
    rcases sign_cases (sub_ne_zero.2 (k.x_ne_x1 h).symm) with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
    simp only [a, a', b, b', ite_true, ite_false] <;> (try split_ifs) <;> omega

/-- The finite points off x0 with signs a and b. -/
noncomputable def signClass (a b : ℤ) : Finset C.Point :=
  {P | P ≠ 0 ∧ xOf P ≠ k.x0 ∧ k.signDirect P = a ∧ k.signOther P = b}

private theorem card_x0 : #{P : C.Point | P ≠ 0 ∧ xOf P = k.x0} = 2 := by
  rw [card_xOf, ite_eq_left (k.g_x0 ▸ k.isSquare_eta_cube)]

private theorem card_finite : (#(univ.erase (0 : C.Point)) : ℤ) = C.p - trace C := by
  have := C.n_pos
  rw [card_erase_of_mem (mem_univ _), card_univ, card_point, trace]; omega

private theorem sum_x0 (c : ℤ) : ∑ P ∈ univ.erase (0 : C.Point), (if xOf P = k.x0 then c else 0) = 2 * c := by
  have : (univ.erase (0 : C.Point)).filter (fun P => xOf P = k.x0)
      = ({P | P ≠ 0 ∧ xOf P = k.x0} : Finset C.Point) := by ext P; simp
  rw [← sum_filter, this, sum_const, k.card_x0, nsmul_eq_mul]; rfl

/-- The size of each class. -/
theorem card_signClass {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    4 * (#(k.signClass a b) : ℤ)
      = C.p - trace C - 2 + (a + b) * (trace C - 1) + a * b * (1 + k.crossSum) := by
  have h : ∀ P ∈ univ.erase (0 : C.Point), 4 * (if P ∈ k.signClass a b then 1 else 0 : ℤ)
      = 1 + a * k.signDirect P + b * k.signOther P + a * b * (k.signDirect P * k.signOther P)
        - if xOf P = k.x0 then 1 + b else 0 := by
    intro P hP
    have h0 := ne_of_mem_erase hP
    by_cases hx : xOf P = k.x0
    · simp [signClass, hx, k.signs_x0 hx]
    · rcases k.signDirect_cases hx with e | e <;> rcases k.signOther_cases h0 with e' | e' <;>
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [signClass, h0, hx, e, e']
  have hs := sum_congr rfl h
  rw [← mul_sum, sum_boole, filter_mem_eq_inter,
    inter_eq_right.2 fun P hP => mem_erase.2 ⟨(mem_filter.1 hP).2.1, mem_univ _⟩] at hs
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, k.sum_signDirect, k.sum_signOther, k.sum_sign_mul,
    k.sum_x0, sum_const, nsmul_eq_mul, card_finite] at hs
  linear_combination hs

/-- The points with both signs 1, with both signs -1, and with different signs. -/
theorem card_signClasses :
    4 * (#(k.signClass 1 1) : ℤ) = C.p - 3 + trace C + k.crossSum ∧
    4 * (#(k.signClass (-1) (-1)) : ℤ) = C.p + 1 - 3 * trace C + k.crossSum ∧
    4 * (#(k.signClass 1 (-1)) : ℤ) = C.p - 3 - trace C - k.crossSum ∧
    4 * (#(k.signClass (-1) 1) : ℤ) = C.p - 3 - trace C - k.crossSum := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [k.card_signClass (by simp) (by simp)] <;> ring

/-! ## The distance -/

private theorem dev_le {P : C.Point} (h : P ≠ 0) :
    |2 * |(fibre k.mapCore P : ℤ) - (C.p - 1 + trace C)| - |trace C| * (1 + k.signDirect P * k.signOther P)|
      ≤ 4 + (if xOf P = k.x0 then |trace C| else 0) + if k.IsP0 P then (C.p : ℤ) else 0 := by
  by_cases hx : xOf P = k.x0
  · have hb := k.bad_eq
    have := C.p_mod_four
    have := k.two_mul_abs_trace_lt
    have e : k.eta / (k.x1 - k.x0) = 1 := by rw [x1, add_sub_cancel_left, div_self k.eta_ne_zero]
    rw [k.fibre_mapCore h, (k.signs_x0 hx).1, zero_mul, add_zero, mul_one]
    simp only [direct, other, IsP0, hx, sub_self, zero_div, e, IsSquare.one, ite_true, true_and]
    split_ifs <;> rw [abs_le] <;> simp only [abs_eq_max_neg] at * <;> omega
  · obtain ⟨d, d0, d2, e⟩ := k.fibre_eq_signs h hx
    rw [ite_eq_right hx, ite_eq_right fun hB : k.IsP0 P => hx hB.1]
    rcases k.signDirect_cases hx with a | a <;> rcases k.signOther_cases h with b | b <;>
      rw [a, b] at e ⊢ <;> rw [abs_le] <;> simp only [abs_eq_max_neg] <;> omega

private theorem sum_dev_le :
    |2 * ∑ P, |(fibre k.mapCore P : ℤ) - (C.p - 1 + trace C)| - |trace C| * (C.n + k.crossSum)|
      ≤ 7 * C.p + 4 * |trace C| - 2 := by
  have h := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun P (hP : P ∈ univ.erase (0 : C.Point)) => k.dev_le (ne_of_mem_erase hP))
  have hB : ∑ P ∈ univ.erase (0 : C.Point), (if k.IsP0 P then (C.p : ℤ) else 0) ≤ C.p := by
    have : (univ.erase (0 : C.Point)).filter k.IsP0 = ({P | P ≠ 0 ∧ k.IsP0 P} : Finset C.Point) := by
      ext P; simp
    have h1 : (#{P : C.Point | P ≠ 0 ∧ k.IsP0 P} : ℤ) ≤ 1 := by exact_mod_cast k.card_isP0
    rw [← sum_filter, this, sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) h1
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, k.sum_sign_mul, k.sum_x0, sum_const, nsmul_eq_mul,
    card_finite, mul_one] at h
  have := k.two_mul_abs_trace_lt
  have hn : (C.n : ℤ) + k.crossSum = C.p - trace C + (1 + k.crossSum) := by unfold trace; ring
  rw [← add_sum_erase _ _ (mem_univ (0 : C.Point)), fibre_mapCore_zero, hn]
  generalize |trace C| * (C.p - trace C + (1 + k.crossSum)) = M at h ⊢
  generalize ∑ P ∈ univ.erase (0 : C.Point), |(fibre k.mapCore P : ℤ) - (C.p - 1 + trace C)| = S at h ⊢
  generalize ∑ P ∈ univ.erase (0 : C.Point), (if k.IsP0 P then (C.p : ℤ) else 0) = T at h hB
  rw [abs_le] at h ⊢
  simp only [abs_eq_max_neg] at *
  omega

/-- The distance in terms of the trace and the character sum. -/
theorem abs_tv_mapCore_sub_le_crossSum :
    |tv k.mapCore - |(trace C : ℝ)| * (C.n + k.crossSum) / (4 * C.p ^ 2)|
      ≤ (7 * C.p + 8 * |(trace C : ℝ)| + 2 * (trace C : ℝ) ^ 2) / (4 * C.p ^ 2) := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  have hn : (0 : ℝ) < C.n := by exact_mod_cast C.n_pos
  have h1 : |2 * ∑ P, |(fibre k.mapCore P : ℝ) - (C.p - 1 + trace C)| - |(trace C : ℝ)| * (C.n + k.crossSum)|
      ≤ 7 * C.p + 4 * |(trace C : ℝ)| - 2 := by exact_mod_cast k.sum_dev_le
  have h2 : abs (∑ P, |(fibre k.mapCore P : ℝ) - C.p ^ 2 / C.n|
      - ∑ P, |(fibre k.mapCore P : ℝ) - (C.p - 1 + trace C)|) ≤ ((trace C : ℝ) - 1) ^ 2 := by
    rw [← sum_sub_distrib]
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (g := fun _ => ((trace C : ℝ) - 1) ^ 2 / C.n)
      fun P _ => (abs_abs_sub_abs_le _ _).trans_eq ?_)).trans_eq ?_
    · rw [sub_sub_sub_cancel_left, mean_eq, sub_add_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
    · rw [sum_const, card_univ, card_point, nsmul_eq_mul]; field_simp
  have h3 : tv k.mapCore = 2 * (∑ P, |(fibre k.mapCore P : ℝ) - C.p ^ 2 / C.n|) / (4 * C.p ^ 2) := by
    have (P : C.Point) : |(fibre k.mapCore P : ℝ) / ((C.p * C.p : ℕ) : ℝ) - 1 / (C.n : ℝ)|
        = |(fibre k.mapCore P : ℝ) - C.p ^ 2 / C.n| / C.p ^ 2 := by
      rw [← abs_of_pos (pow_pos hp 2), ← abs_div, abs_of_pos (pow_pos hp 2)]
      congr 1; push_cast; field_simp
    rw [tv, Fintype.card_prod, card_F, card_point]
    simp only [this, ← sum_div]
    ring
  rw [h3, ← sub_div, abs_div, abs_of_pos (a := 4 * (C.p : ℝ) ^ 2) (by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have := neg_abs_le (trace C : ℝ)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- DERIVE on uniform field elements is at distance |trace| / 4p from uniform, up to 25 / p. -/
theorem abs_tv_mapCore_sub_le : |tv k.mapCore - |(trace C : ℝ)| / (4 * C.p)| ≤ 25 / C.p := by
  have hp : (4 : ℝ) ≤ C.p := by exact_mod_cast C.three_lt_p
  have h1 := k.abs_tv_mapCore_sub_le_crossSum
  have hT := abs_trace_le C
  have hK := k.abs_crossSum_le
  have hs : √(C.p : ℝ) * √(C.p : ℝ) = C.p := Real.mul_self_sqrt (by positivity)
  have h2 : 2 ≤ √(C.p : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hn : (C.n : ℝ) = C.p + 1 - trace C := by rw [trace_cast]; ring
  have h3 : |(1 - trace C + k.crossSum : ℝ)| ≤ 1 + 38 * √(C.p : ℝ) := by
    rw [abs_le] at *; constructor <;> linarith
  have h4 : abs (|(trace C : ℝ)| * (C.n + k.crossSum) / (4 * C.p ^ 2) - |(trace C : ℝ)| / (4 * C.p))
      ≤ 2 * √(C.p : ℝ) * (1 + 38 * √(C.p : ℝ)) / (4 * C.p ^ 2) := by
    have : |(trace C : ℝ)| * (C.n + k.crossSum) / (4 * C.p ^ 2) - |(trace C : ℝ)| / (4 * C.p)
        = |(trace C : ℝ)| * (1 - trace C + k.crossSum) / (4 * C.p ^ 2) := by rw [hn]; field_simp; ring
    rw [this, abs_div, abs_mul, abs_abs, abs_of_pos (a := 4 * (C.p : ℝ) ^ 2) (by positivity)]
    gcongr
  have h5 : (trace C : ℝ) ^ 2 ≤ 4 * C.p := by
    rw [← sq_abs]; nlinarith [abs_nonneg (trace C : ℝ)]
  refine ((abs_sub_le _ _ _).trans (add_le_add h1 h4)).trans ?_
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 7 * C.p + 8 * |(trace C : ℝ)| + 2 * (trace C : ℝ) ^ 2 + 2 * √(C.p : ℝ) * (1 + 38 * √(C.p : ℝ))
      ≤ 100 * C.p := by nlinarith
  nlinarith

end Consts

end HashToGroup.Proof
