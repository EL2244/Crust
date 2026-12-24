import Proof.Derive.Tight
import Proof.Simulator

/-! # Further counts -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

theorem sum_chi_eq (f : C.F → C.F) :
    ∑ s, quadraticChar C.F (g C (f s)) = 2 * (#{s | IsSquare (g C (f s))} : ℤ) - C.p := by
  have (s : C.F) : quadraticChar C.F (g C (f s)) = 2 * (if IsSquare (g C (f s)) then 1 else 0) - 1 := by
    split_ifs with h
    · rw [(quadraticChar_one_iff_isSquare (g_ne_zero _)).2 h]; rfl
    · rw [quadraticChar_neg_one_iff_not_isSquare.2 h]; rfl
  simp only [this, sum_sub_distrib, ← mul_sum, sum_boole]
  simp [card_F]

namespace Consts
variable (k : Consts C)

/-- The total branch takes its first abscissa for (p - 1)/2 values of t. -/
theorem card_total_sq : #{t : C.F | IsSquare (g C (k.x0 + k.eta * t ^ 2))} = (C.p - 1) / 2 := by
  have h1 := sum_sq_eq (C := C) fun a => quadraticChar C.F (g C (k.x0 + k.eta * a))
  have h2 := sum_sq_eq (C := C) fun a => quadraticChar C.F (g C (k.x0 - k.eta * a))
  have h3 : ∑ a : C.F, quadraticChar C.F (g C (k.x0 + k.eta * a)) = -trace C := by
    rw [← sum_chi_g]
    exact Fintype.sum_bijective (fun a => k.x0 + k.eta * a) (Finite.injective_iff_bijective.1 fun a b h =>
      mul_left_cancel₀ k.eta_ne_zero (add_left_cancel h)) _ _ fun _ => rfl
  rw [← Equiv.sum_comp (Equiv.neg C.F) fun a => (quadraticChar C.F a + 1) * _] at h2
  have hn (a : C.F) : quadraticChar C.F (-a) = -quadraticChar C.F a := by
    rw [← neg_one_mul a, map_mul, chi_neg_one, neg_one_mul]
  simp only [Equiv.neg_apply, hn, mul_neg, sub_neg_eq_add, add_mul, neg_mul, one_mul, sum_add_distrib,
    sum_neg_distrib, h3] at h1 h2
  rw [sum_chi_eq] at h1 h2
  have h4 : #{s : C.F | IsSquare (g C (k.x0 - k.eta * s ^ 2))} + k.bad = C.p := by
    refine Eq.trans ?_ ((card_filter_add_card_filter_not (s := univ) k.good).trans card_F)
    unfold bad; congr
  have := k.bad_eq
  omega

/-- Every line in a direction with d0 + d1 and d0 + 2 d1 not zero. -/
theorem fibre_direction (a b : C.F) {d e : C.F} (hs : d + e ≠ 0) (ht : d + 2 * e ≠ 0) (P : C.Point) :
    fibre (fun j => k.mapMixed (a + j * d, b + j * e)) P ≤ if k.IsP0 P then 3 else 2 := by
  have h1 : Function.Injective fun j => a + j * d + (b + j * e) := fun x y h =>
    mul_right_cancel₀ hs (by linear_combination h)
  have h2 : Function.Injective fun j => a + j * d + (b + j * e) + (b + j * e) := fun x y h =>
    mul_right_cancel₀ ht (by linear_combination h)
  split_ifs with h
  exacts [k.fibre_line_le _ _ h1 h2 P, k.fibre_line_le_two _ _ h1 h2 h]

/-- At P0 a try accepts (p + 1)/2 + bad = p + τ of the 2p coins. -/
theorem card_sampleMixed_base : (#{c | (k.sampleMixed k.base c).isSome} : ℤ) = C.p + trace C := by
  have hB := (k.isP0_iff k.base_ne_zero).2 rfl
  have h := (k.sampleMixed3_exact k.base_ne_zero).card_isSome
  rw [fibre_base, card_filter, Fintype.sum_prod_type, Fin.sum_univ_three] at h
  have h2 : ∑ w, (if (k.sampleMixed3 k.base (2, w)).isSome then 1 else 0) = k.bad := by
    rw [bad, card_filter]
    refine sum_congr rfl fun w _ => ?_
    by_cases g : k.good w <;> simp [sampleMixed3, sampleCore3, hB, g]
  rw [card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  have h0 (w) : k.sampleMixed3 k.base (0, w) = k.sampleMixed k.base (false, w) := by simp [sampleMixed3, sampleCore3, sampleMixed]
  have h1 (w) : k.sampleMixed3 k.base (1, w) = k.sampleMixed k.base (true, w) := by simp [sampleMixed3, sampleCore3, sampleMixed]
  simp only [h0, h1, h2] at h
  have := k.bad_eq; have := C.p_mod_four
  omega

/-- The distance from the count alone, for positive trace. -/
theorem tv_mapMixed_lt (hT : 0 < trace C) : tv k.mapMixed < (2 * trace C + 3) / (4 * C.p) := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  have hn : (0 : ℝ) < C.n := by exact_mod_cast C.n_pos
  have hT' : (1 : ℝ) ≤ trace C := by exact_mod_cast hT
  set θ : ℝ := (trace C - 1) ^ 2 / C.n with hθ
  have h0 : 0 ≤ θ := by positivity
  have hb (P : C.Point) : |(fibre k.mapMixed P : ℝ) - C.p ^ 2 / C.n|
      ≤ trace C + θ + ((if P = 0 then (C.p : ℝ) - 1 else 0) + if P = k.base then ((C.p : ℝ) + 1) / 2 else 0) := by
    rw [mean_eq, ← hθ, abs_le]
    by_cases h : P = 0
    · have hp1 : (1 : ℝ) ≤ C.p := by exact_mod_cast C.p_prime.pos
      rw [if_pos h, if_neg (h ▸ k.base_ne_zero.symm), h, fibre_mapMixed, fibre_mapCore_zero]
      constructor <;> push_cast <;> linarith
    · rw [if_neg h]
      split_ifs with hB
      · have : 2 * (fibre k.mapMixed P : ℤ) = 3 * C.p - 1 + 4 * trace C := by
          have := k.bad_eq; have := C.p_mod_four
          rw [hB, fibre_base]; omega
        have : 2 * (fibre k.mapMixed P : ℝ) = 3 * C.p - 1 + 4 * trace C := by exact_mod_cast this
        constructor <;> linarith
      · have l := k.fibre_mapCore_ge h
        have u := k.fibre_mapCore_le_of_not_isP0 h (mt (k.isP0_iff h).1 hB)
        rw [min_eq_right hT.le] at l
        rw [max_eq_left hT] at u
        have l' : (C.p : ℝ) - 1 + 2 * 0 ≤ fibre k.mapCore P := by exact_mod_cast l
        have u' : (fibre k.mapCore P : ℝ) ≤ C.p - 1 + 2 * trace C := by exact_mod_cast u
        rw [fibre_mapMixed]
        constructor <;> linarith
  have hs := sum_le_sum fun P (_ : P ∈ univ) => hb P
  simp only [sum_add_distrib, sum_const, card_univ, card_point, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true] at hs
  have e (P : C.Point) : |(fibre k.mapMixed P : ℝ) / (C.p * C.p : ℕ) - 1 / C.n|
      = |(fibre k.mapMixed P : ℝ) - C.p ^ 2 / C.n| / C.p ^ 2 := by
    rw [← abs_of_pos (pow_pos hp 2), ← abs_div, abs_of_pos (pow_pos hp 2)]
    congr 1; push_cast; field_simp
  have h1 : C.n * θ = (trace C - 1) ^ 2 := by rw [hθ]; field_simp
  have h2 : (C.n : ℝ) = C.p + 1 - trace C := by rw [trace_cast]; ring
  rw [tv, Fintype.card_prod, card_F, card_point]
  simp only [e, ← sum_div]
  rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
  generalize ∑ P, |(fibre k.mapMixed P : ℝ) - C.p ^ 2 / C.n| = S at hs ⊢
  rw [h1, h2] at hs
  have : 2 * S < (2 * trace C + 3) * C.p := by linarith
  nlinarith

end Consts
end HashToGroup.Proof
