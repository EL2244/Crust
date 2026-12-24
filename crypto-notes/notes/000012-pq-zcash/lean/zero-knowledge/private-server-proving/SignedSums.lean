import Mathlib
/-! The tail bound for signed sums (`anti_norm`, Lemma E.2), folding by powers of a challenge
(Lemma E.3) and rejection sampling in a box (Lemma E.4). -/
open Finset
namespace PrivateServerProving.HoeffdingCoins
set_option linter.unusedSectionVars false

section Hoeff
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

def sgn (b : Bool) : ℝ := if b then 1 else -1

open Classical in
theorem hoeff_one (a : I → ℝ) (V r : ℝ) (hV : 0 < V) (hr : 0 ≤ r) (ha : ∑ i, a i ^ 2 ≤ V ^ 2) :
    ((univ.filter fun u : I → Bool => r * V < ∑ i, sgn (u i) * a i).card : ℝ)
      ≤ 2 ^ Fintype.card I * Real.exp (-r ^ 2 / 2) := by
  set t := r / V with ht
  have ht0 : 0 ≤ t := div_nonneg hr hV.le
  have htV : t * V = r := div_mul_cancel₀ r hV.ne'
  have h1 : ((univ.filter fun u : I → Bool => r * V < ∑ i, sgn (u i) * a i).card : ℝ)
      ≤ ∑ u : I → Bool, Real.exp (-r ^ 2) * ∏ i, Real.exp (t * (sgn (u i) * a i)) := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun u _ => ?_
    rw [← Real.exp_sum, ← Real.exp_add, ← mul_sum]
    split_ifs with h
    · apply Real.one_le_exp
      have := mul_le_mul_of_nonneg_left h.le ht0
      have e : t * (r * V) = r ^ 2 := by rw [mul_left_comm, htV]; ring
      linarith
    · exact (Real.exp_pos _).le
  have h2 : ∑ u : I → Bool, ∏ i, Real.exp (t * (sgn (u i) * a i))
      = ∏ i, ∑ b : Bool, Real.exp (t * (sgn b * a i)) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have h3 : ∏ i, ∑ b : Bool, Real.exp (t * (sgn b * a i)) ≤ ∏ i, 2 * Real.exp ((t * a i) ^ 2 / 2) := by
    gcongr with i _
    have := Real.cosh_le_exp_half_sq (t * a i)
    rw [Real.cosh_eq] at this
    simp only [Fintype.sum_bool, sgn, if_true, Bool.false_eq_true, if_false, one_mul, neg_mul, mul_neg]
    linarith
  have h4 : ∏ i, 2 * Real.exp ((t * a i) ^ 2 / 2) ≤ 2 ^ Fintype.card I * Real.exp (r ^ 2 / 2) := by
    rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum]
    gcongr
    have e : ∑ i, (t * a i) ^ 2 / 2 = t ^ 2 * (∑ i, a i ^ 2) / 2 := by
      rw [mul_sum, sum_div]; exact sum_congr rfl fun i _ => by ring
    have := mul_le_mul_of_nonneg_left ha (sq_nonneg t)
    have e2 : t ^ 2 * V ^ 2 = r ^ 2 := by rw [← mul_pow, htV]
    rw [e]; linarith
  rw [← mul_sum, h2] at h1
  have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) (Real.exp_pos (-r ^ 2)).le
  have e : Real.exp (-r ^ 2) * (2 ^ Fintype.card I * Real.exp (r ^ 2 / 2))
      = 2 ^ Fintype.card I * Real.exp (-r ^ 2 / 2) := by
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  linarith

open Classical in
theorem hoeff_abs (a : I → ℝ) (V r : ℝ) (hV : 0 < V) (hr : 0 ≤ r) (ha : ∑ i, a i ^ 2 ≤ V ^ 2) :
    ((univ.filter fun u : I → Bool => r * V < |∑ i, sgn (u i) * a i|).card : ℝ)
      ≤ 2 * (2 ^ Fintype.card I * Real.exp (-r ^ 2 / 2)) := by
  have h1 := hoeff_one a V r hV hr ha
  have h2 := hoeff_one (fun i => - a i) V r hV hr (by simpa using ha)
  have h3 : (univ.filter fun u : I → Bool => r * V < |∑ i, sgn (u i) * a i|) ⊆
      (univ.filter fun u : I → Bool => r * V < ∑ i, sgn (u i) * a i) ∪
      (univ.filter fun u : I → Bool => r * V < ∑ i, sgn (u i) * - a i) := by
    intro u hu
    simp only [mem_filter, mem_univ, true_and, mem_union, mul_neg, sum_neg_distrib] at hu ⊢
    exact lt_abs.mp hu
  have h4 := (card_le_card h3).trans (card_union_le _ _)
  have h5 := (Nat.cast_le (α := ℝ)).mpr h4
  push_cast at h5
  linarith

open Classical in
/-- The same with V the norm of a itself, which may be zero. -/
theorem hoeff_norm (a : I → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ((univ.filter fun u : I → Bool => r * √(∑ i, a i ^ 2) < |∑ i, sgn (u i) * a i|).card : ℝ)
      ≤ 2 * (2 ^ Fintype.card I * Real.exp (-r ^ 2 / 2)) := by
  have h0 : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rcases h0.eq_or_lt with e | h
  · have z : ∀ i, a i = 0 := fun i =>
      pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (a i)).1 e.symm i (mem_univ i))
    simp only [z, mul_zero, sum_const_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.sqrt_zero, lt_self_iff_false, filter_false, card_empty, Nat.cast_zero]
    positivity
  · exact hoeff_abs a _ r (Real.sqrt_pos.2 h) hr (Real.sq_sqrt h0).ge

open Classical in
/-- One coefficient, with a sign for each I and one for each K: the sum passes r² ‖a‖₂ rarely. -/
theorem anti_norm (a : I → K → ℝ) (V r : ℝ) (hV : 0 < V) (hr : 0 ≤ r) (ha : ∑ k, ∑ i, a i k ^ 2 ≤ V ^ 2) :
    ((univ.filter fun p : (I → Bool) × (K → Bool) =>
        r ^ 2 * V < |∑ k, ∑ i, sgn (p.1 i) * sgn (p.2 k) * a i k|).card : ℝ)
      ≤ 2 * (Fintype.card K + 1) * Real.exp (-r ^ 2 / 2) * (2 ^ Fintype.card I * 2 ^ Fintype.card K) := by
  rcases hr.eq_or_lt with rfl | hr
  · have := (Nat.cast_le (α := ℝ)).mpr (card_le_univ (univ.filter fun p : (I → Bool) × (K → Bool) =>
        (0 : ℝ) ^ 2 * V < |∑ k, ∑ i, sgn (p.1 i) * sgn (p.2 k) * a i k|))
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat] at this
    refine this.trans (le_mul_of_one_le_left (by positivity) ?_)
    have : (0 : ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero]
    linarith
  set V2 := r * V with hV2
  have p2 : 0 < V2 := by positivity
  have eV : r ^ 2 * V = r * V2 := by rw [hV2]; ring
  set E := Real.exp (-r ^ 2 / 2) with hE
  set bad := univ.biUnion fun k : K => univ.filter fun u : I → Bool =>
    r * √(∑ i, a i k ^ 2) < |∑ i, sgn (u i) * a i k| with hbad
  have hb : (bad.card : ℝ) ≤ Fintype.card K * (2 * (2 ^ Fintype.card I * E)) := by
    have h1 := (Nat.cast_le (α := ℝ)).mpr (card_biUnion_le (s := (univ : Finset K))
      (t := fun k : K => univ.filter fun u : I → Bool => r * √(∑ i, a i k ^ 2) < |∑ i, sgn (u i) * a i k|))
    push_cast at h1
    exact h1.trans ((sum_le_sum fun k _ => hoeff_norm (fun i => a i k) r hr.le).trans (by simp [hE]))
  have e : ((univ.filter fun p : (I → Bool) × (K → Bool) =>
        r * V2 < |∑ k, ∑ i, sgn (p.1 i) * sgn (p.2 k) * a i k|).card : ℝ)
      = ∑ u : I → Bool, ((univ.filter fun u' : K → Bool =>
        r * V2 < |∑ k, sgn (u' k) * ∑ i, sgn (u i) * a i k|).card : ℝ) := by
    have : ∀ (u : I → Bool) (u' : K → Bool), ∑ k, ∑ i, sgn (u i) * sgn (u' k) * a i k
        = ∑ k, sgn (u' k) * ∑ i, sgn (u i) * a i k := fun u u' =>
      sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    simp only [this, card_filter, Fintype.sum_prod_type]
    push_cast; rfl
  have hE0 : 0 < E := Real.exp_pos _
  have pt : ∀ u : I → Bool, ((univ.filter fun u' : K → Bool =>
        r * V2 < |∑ k, sgn (u' k) * ∑ i, sgn (u i) * a i k|).card : ℝ)
      ≤ 2 * (2 ^ Fintype.card K * E) + if u ∈ bad then (2 : ℝ) ^ Fintype.card K else 0 := by
    intro u
    split_ifs with hu
    · have := (Nat.cast_le (α := ℝ)).mpr (card_le_univ (univ.filter fun u' : K → Bool =>
        r * V2 < |∑ k, sgn (u' k) * ∑ i, sgn (u i) * a i k|))
      simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at this
      have : (0 : ℝ) ≤ 2 * (2 ^ Fintype.card K * E) := by positivity
      linarith
    · rw [add_zero]
      refine hoeff_abs _ V2 r p2 hr.le ?_
      simp only [hbad, mem_biUnion, mem_univ, true_and, mem_filter, not_exists, not_lt] at hu
      have : ∑ k, (∑ i, sgn (u i) * a i k) ^ 2 ≤ ∑ k, r ^ 2 * ∑ i, a i k ^ 2 :=
        sum_le_sum fun k _ => by
          rw [← sq_abs, ← Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg (a i k)), ← mul_pow]
          gcongr; exact hu k
      rw [← mul_sum] at this
      rw [hV2, mul_pow]
      exact this.trans (mul_le_mul_of_nonneg_left ha (sq_nonneg r))
  have s := sum_le_sum fun u (_ : u ∈ (univ : Finset (I → Bool))) => pt u
  rw [← e, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul] at s
  simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at s
  rw [eV]
  have := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 2 ^ Fintype.card K)
  nlinarith

open Classical in
/-- Row signs: entries |a i k| ≤ c. -/
theorem anti_real [Nonempty I] [Nonempty K] (a : I → K → ℝ) (c r : ℝ) (hc : 0 < c) (hr : 0 < r)
    (ha : ∀ i k, |a i k| ≤ c) :
    ((univ.filter fun p : (I → Bool) × (K → Bool) =>
        r ^ 2 * √(Fintype.card I * Fintype.card K) * c
          < |∑ k, ∑ i, sgn (p.1 i) * sgn (p.2 k) * a i k|).card : ℝ)
      ≤ 2 * (Fintype.card K + 1) * Real.exp (-r ^ 2 / 2) * (2 ^ Fintype.card I * 2 ^ Fintype.card K) := by
  have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  simp only [mul_assoc (r ^ 2)]
  refine anti_norm a _ r (by positivity) hr.le ?_
  have : ∑ k, ∑ i, a i k ^ 2 ≤ ∑ _k : K, ∑ _i : I, c ^ 2 :=
    sum_le_sum fun k _ => sum_le_sum fun i _ => by rw [← sq_abs]; gcongr; exact ha i k
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simp only [sum_const, card_univ, nsmul_eq_mul] at this
  linarith

variable {A : Type*} [Fintype A] [DecidableEq A]

open Classical in
/-- Coefficient signs: a sign for each row and coefficient, and for each column and coefficient. The entry at
coefficients x, y is at most c |φ x y|, and w bounds the norm of φ. -/
theorem anti_coeff [Nonempty I] [Nonempty K] (φ : A → A → ℝ) (a : I × A → K × A → ℝ) (c w r : ℝ)
    (hc : 0 < c) (hw : 0 < w) (hr : 0 ≤ r) (hφ : ∑ y, ∑ x, φ x y ^ 2 ≤ w ^ 2)
    (ha : ∀ i k, |a i k| ≤ c * |φ i.2 k.2|) :
    ((univ.filter fun p : (I × A → Bool) × (K × A → Bool) =>
        r ^ 2 * (√(Fintype.card I * Fintype.card K) * w * c)
          < |∑ k, ∑ i, sgn (p.1 i) * sgn (p.2 k) * a i k|).card : ℝ)
      ≤ 2 * (Fintype.card (K × A) + 1) * Real.exp (-r ^ 2 / 2)
        * (2 ^ Fintype.card (I × A) * 2 ^ Fintype.card (K × A)) := by
  have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  refine anti_norm a _ r (by positivity) hr ?_
  have h1 : ∑ k, ∑ i, a i k ^ 2 ≤ ∑ k : K × A, ∑ i : I × A, c ^ 2 * φ i.2 k.2 ^ 2 :=
    sum_le_sum fun k _ => sum_le_sum fun i _ => by
      rw [← sq_abs, ← sq_abs (φ i.2 k.2), ← mul_pow]; gcongr; exact ha i k
  have h2 : ∑ k : K × A, ∑ i : I × A, c ^ 2 * φ i.2 k.2 ^ 2
      = Fintype.card I * Fintype.card K * c ^ 2 * ∑ y, ∑ x, φ x y ^ 2 := by
    simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    ring
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have h3 := mul_le_mul_of_nonneg_left hφ (by positivity : (0 : ℝ) ≤ Fintype.card I * Fintype.card K * c ^ 2)
  linarith

open Classical in
/-- The priced row of Section H: M = 1390, n' = 4096, λ = 135, w₂² = 279, r² = 218, L = 1 and
B₁ ≤ 2.42·10¹⁰. One coefficient passes B_Z = 8.42·10¹⁷ with probability at most 2⁻¹²⁸ / (3λ). With
B₂ ≤ 2.38·10¹⁸ and B₃ ≤ 5.3·10¹¹, the first inequality of Lemma E.3 holds for q ≥ 5.61·10¹⁸, which is below 2^62.3 = 2^(89·7/10). -/
theorem priced_row (hI : Fintype.card I = 1390) (hK : Fintype.card K = 4096) (hA : Fintype.card A = 135)
    (φ : A → A → ℝ) (a : I × A → K × A → ℝ) (hφ : ∑ y, ∑ x, φ x y ^ 2 ≤ 279)
    (ha : ∀ i k, |a i k| ≤ 4 * 242e8 * |φ i.2 k.2|) :
    ((univ.filter fun p : (I × A → Bool) × (K × A → Bool) =>
        842e15 < |∑ k, ∑ i, sgn (p.1 i) * sgn (p.2 k) * a i k|).card : ℝ) * (3 * 135 * 2 ^ 128)
      ≤ Fintype.card ((I × A → Bool) × (K × A → Bool)) ∧
    (∀ q : ℕ, 561 * 10 ^ 16 ≤ q → 842 * 10 ^ 15 + 2 * (238 * 10 ^ 16) + 1 + 53 * 10 ^ 10 < q) ∧
    (561 * 10 ^ 16) ^ 10 < (2 ^ 89) ^ 7 := by
  refine ⟨?_, fun q hq => by omega, by norm_num⟩
  haveI : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  haveI : Nonempty K := Fintype.card_pos_iff.1 (by omega)
  have h := anti_coeff φ a (4 * 242e8) √279 √218 (by norm_num) (by positivity) (by positivity)
    (by rw [Real.sq_sqrt (by norm_num)]; exact hφ) ha
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 218)] at h
  have t : 218 * (√((Fintype.card I : ℝ) * Fintype.card K) * √279 * (4 * 242e8)) ≤ 842e15 := by
    have : √((Fintype.card I : ℝ) * Fintype.card K) * √279 ≤ 39856 := by
      rw [← Real.sqrt_mul (by positivity), hI, hK]
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have h' := ((Nat.cast_le (α := ℝ)).2 (card_le_card fun p hp =>
    mem_filter.2 ⟨mem_univ _, t.trans_lt (mem_filter.1 hp).2⟩ :
      (univ.filter fun p : (I × A → Bool) × (K × A → Bool) =>
        842e15 < |∑ k, ∑ i, sgn (p.1 i) * sgn (p.2 k) * a i k|).card ≤ _)).trans h
  have x : Real.exp (-218 / 2) * 2.7182818283 ^ 109 ≤ 1 := by
    have : (2.7182818283 : ℝ) ^ 109 ≤ Real.exp 109 := by
      rw [show (109 : ℝ) = (109 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
    refine (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; norm_num
  have y : 2 * ((Fintype.card (K × A) : ℝ) + 1) * Real.exp (-218 / 2) * (3 * 135 * 2 ^ 128) ≤ 1 := by
    rw [Fintype.card_prod, hK, hA]
    have : (2 * (((4096 * 135 : ℕ) : ℝ) + 1)) * (3 * 135 * 2 ^ 128) ≤ 2.7182818283 ^ 109 := by norm_num
    have := mul_le_mul_of_nonneg_left this (Real.exp_pos (-218 / 2)).le
    linarith
  have z : (Fintype.card ((I × A → Bool) × (K × A → Bool)) : ℝ)
      = 2 ^ Fintype.card (I × A) * 2 ^ Fintype.card (K × A) := by
    rw [Fintype.card_prod (I × A → Bool), Fintype.card_fun, Fintype.card_fun, Fintype.card_bool]; push_cast; rfl
  rw [z]
  generalize (2 : ℝ) ^ Fintype.card (I × A) * 2 ^ Fintype.card (K × A) = S at h' ⊢
  have S0 : 0 ≤ S := by
    by_contra n
    have : 2 * ((Fintype.card (K × A) : ℝ) + 1) * Real.exp (-218 / 2) * S < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (not_le.1 n)
    linarith [(Nat.cast_nonneg _).trans h']
  refine (mul_le_mul_of_nonneg_right h' (by positivity)).trans ?_
  have := mul_le_mul_of_nonneg_right y S0
  linarith

/-- The norm is needed: at the same sizes, with B₁ ≥ 2.41·10¹⁰ and B₂ ≥ 2.37·10¹⁸, the threshold of
`anti_real`, which charges every entry the largest bound, leaves no modulus below 2⁶³. -/
theorem largest_entry_too_wide :
    (2 : ℝ) ^ 63 < 218 * √((1390 * 135) * (4096 * 135)) * (4 * 241e8) + 2 * 237e16 := by
  have : (322000 : ℝ) ≤ √((1390 * 135) * (4096 * 135)) := Real.le_sqrt_of_sq_le (by norm_num)
  norm_num at this ⊢
  linarith
end Hoeff

/-- power fold: a nonzero error vector of length m survives all but m challenges. -/
theorem power_fold {E : Type*} [Field E] [Fintype E] [DecidableEq E] (m : ℕ) (e : Fin m → E)
    (he : e ≠ 0) : (univ.filter fun g : E => ∑ j, e j * g ^ (j : ℕ) = 0).card < m := by
  by_contra hc
  push Not at hc
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq hc
  let v : Fin m → E := fun i => (s.equivFinOfCardEq hcard).symm i
  have hv : Function.Injective v := Subtype.val_injective.comp (Equiv.injective _)
  refine he (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hv fun j => ?_)
  have := hs ((s.equivFinOfCardEq hcard).symm j).2
  simpa using this

/-- box rejection: if |z| ≤ β, every t in the inner box is hit by exactly one mask in the outer box. -/
theorem box_rejection (z t B β : ℤ) (hz : |z| ≤ β) (ht : |t| ≤ B - β) :
    ∃! y : ℤ, |y| ≤ B ∧ z + y = t := by
  rw [abs_le] at hz ht
  refine ⟨t - z, ⟨by rw [abs_le]; omega, by ring⟩, ?_⟩
  rintro y ⟨-, h⟩; omega

#print axioms anti_norm
#print axioms anti_real
#print axioms anti_coeff
#print axioms priced_row
#print axioms largest_entry_too_wide
#print axioms power_fold
#print axioms box_rejection
end PrivateServerProving.HoeffdingCoins
