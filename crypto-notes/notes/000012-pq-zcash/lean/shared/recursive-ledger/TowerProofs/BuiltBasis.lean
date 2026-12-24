import TowerProofs.OneTreeCommitment
/-! The built basis X_c (products of s_b over the set bits of c) meets the hypotheses mon, comp, gram of SP.OK; Lagrange data of a radix; the seed certificate. -/
open Finset Polynomial
namespace TowerProofs
variable {F : Type} [Field F] [CharP F 2]
/-- X_c by the lowest bit: X_(2c+b) = X^b * X_c(X^2 + X) -/
noncomputable def XP (c : ℕ) : F[X] := if h : c = 0 then 1 else X ^ (c % 2) * (XP (c / 2)).comp (X ^ 2 + X)
theorem XP_eq (c) : (XP c : F[X]) = X ^ (c % 2) * (XP (c / 2)).comp (X ^ 2 + X) := by
  rw [XP]; split_ifs with h
  · subst h; rw [XP]; simp
  · rfl
theorem XP_mon : Mon (XP : ℕ → F[X]) := fun c => by
  induction c using Nat.strong_induction_on with | _ c ih => ?_
  rw [XP]; split_ifs with h
  · simp [h]
  have d : (X ^ 2 + X : F[X]).natDegree = 2 := by compute_degree!
  have m := (ih (c / 2) (by omega)).1.comp (q := X ^ 2 + X) (by monicity!) (by omega)
  exact ⟨(monic_X_pow _).mul m, by rw [(monic_X_pow _).natDegree_mul m, natDegree_comp, (ih _ (by omega)).2, d, natDegree_X_pow]; omega⟩
theorem XP_split : ∀ (n a j), j < 2 ^ n → (XP (j + 2 ^ n * a) : F[X]) = (XP a).comp ((fun p => p.comp (X ^ 2 + X))^[n] X) * XP j
  | 0, a, j, h => by obtain rfl : j = 0 := by omega
                     rw [XP.eq_1 0]; simp
  | n + 1, a, j, h => by
    rw [XP_eq, XP_eq j, pow_succ' 2 n, mul_assoc 2, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ two_pos, XP_split n a _ (by rw [pow_succ] at h; omega),
      Function.iterate_succ_apply', mul_comp, comp_assoc]; ring
theorem XP_comp (a j) (h : j < 16) : (XP (j + 16 * a) : F[X]) = (XP a).comp (X ^ 16 + X) * XP j := by
  have := XP_split (F := F) 4 a j h
  rwa [show (fun p : F[X] => p.comp (X ^ 2 + X))^[4] X = X ^ 16 + X by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, X_comp, add_comp, pow_comp, CharTwo.add_sq, ← pow_mul]
    ring_nf; reduce_mod_char!] at this
theorem XP_map {K : Type} [Field K] [CharP K 2] (φ : F →+* K) (c) : (XP c).map φ = XP c := by
  induction c using Nat.strong_induction_on with | _ c ih => ?_
  rw [XP.eq_1 (F := F) c, XP.eq_1 (F := K) c]; split_ifs with h
  · simp
  · simp [map_comp, ih (c / 2) (by omega)]
/-- values at the code's points -/
theorem XP_om {cb : ℕ → F} [Fintype F] (hC : Cantor cb) : ∀ n c, c < 2 ^ n → ∀ x < 2 ^ 32, (XP c).eval (om cb x) = ∏ b ∈ range n, if c.testBit b then om cb (x / 2 ^ b) else 1
  | 0, c, h, _, _ => by obtain rfl : c = 0 := by omega
                        rw [XP]; simp
  | n + 1, c, h, x, l => by
    rw [XP_eq, eval_mul, eval_comp, eval_add, eval_pow, eval_pow, eval_X, sq, om_shift hC l, XP_om hC n _ (by rw [pow_succ] at h; omega) _ (by omega), prod_range_succ', mul_comm]
    simp only [Nat.testBit_succ, Nat.div_div_eq_div_mul, pow_succ']
    rcases Nat.mod_two_eq_zero_or_one c with e | e <;> simp [e]
noncomputable def ofB (m : ℕ) : F[X] := ∑ t ∈ range 16, if m.testBit t then X ^ t else 0
def xb : List ℕ := [1, 2, 6, 12, 18, 36, 108, 216, 278, 556, 1652, 3304, 4940, 9880, 27560, 55120]
theorem XP_bits : ∀ j < 16, (XP j : F[X]) = ofB (xb.getD j 0) := by
  have t := CharTwo.two_eq_zero (R := F[X])
  have s : ∀ n a j, j < 2 ^ n → (XP (j + 2 ^ n * a) : F[X]) = _ := XP_split
  have x0 : (XP 0 : F[X]) = 1 := by rw [XP]; simp
  have x1 : (XP 1 : F[X]) = X := by rw [XP_eq]; simp [x0]
  have a1 := s 1 1; have a2 := s 2 1; have a3 := s 3 1
  simp only [x1, Function.iterate_succ, Function.iterate_zero, Function.comp, id, X_comp, add_comp, pow_comp, CharTwo.add_sq, ← pow_mul] at a1 a2 a3
  have : ∀ j < 16, (XP j : F[X]) = (X ^ 8 + X ^ 4 + X ^ 2 + X) ^ (j / 8) * ((X ^ 4 + X) ^ (j / 4 % 2) * ((X ^ 2 + X) ^ (j / 2 % 2) * X ^ (j % 2))) := by
    have b1 : ∀ j < 4, (XP j : F[X]) = (X ^ 2 + X) ^ (j / 2 % 2) * X ^ (j % 2) := fun j h => by
      interval_cases j; exacts [by simp [x0], by simp [x1], by simpa [x0] using a1 0, by simpa [x1] using a1 1]
    have b2 : ∀ j < 8, (XP j : F[X]) = (X ^ 4 + X) ^ (j / 4 % 2) * ((X ^ 2 + X) ^ (j / 2 % 2) * X ^ (j % 2)) := fun j h => by
      by_cases l : j < 4
      · rw [b1 j l, show j / 4 % 2 = 0 by omega]; simp
      · have := a2 (j - 4) (by omega)
        rw [show j - 4 + 2 ^ 2 * 1 = j by omega, b1 (j - 4) (by omega), show (j - 4) / 2 % 2 = j / 2 % 2 by omega, show (j - 4) % 2 = j % 2 by omega] at this
        rw [this, show j / 4 % 2 = 1 by omega]; congr 1; linear_combination X ^ 2 * t
    intro j h
    by_cases l : j < 8
    · rw [b2 j l, show j / 8 = 0 by omega]; simp
    · have := a3 (j - 8) (by omega)
      rw [show j - 8 + 2 ^ 3 * 1 = j by omega, b2 (j - 8) (by omega), show (j - 8) / 2 % 2 = j / 2 % 2 by omega, show (j - 8) % 2 = j % 2 by omega, show (j - 8) / 4 % 2 = j / 4 % 2 by omega] at this
      rw [this, show j / 8 = 1 by omega]; congr 1; ring_nf; reduce_mod_char!
  intro j h; rw [this j h]
  interval_cases j <;> simp [ofB, xb, sum_range_succ, Nat.testBit_eq_decide_div_mod_eq] <;> ring_nf <;> reduce_mod_char!
theorem lam_X (z : F) {t} (h : t ≤ 30) : lam z (X ^ t) = if t = 15 ∨ t = 30 then 1 else 0 := by
  by_cases l : t < 16
  · rw [lam_low z (by simpa using l), coeff_X_pow]; simp [eq_comm, show t ≠ 30 by omega]
  · obtain ⟨i, rfl⟩ : ∃ i, t = i + 16 := ⟨t - 16, by omega⟩
    rw [lam_mod z (q := z • X ^ i - X ^ (i + 1)) ⟨X ^ i, by rw [smul_eq_C_mul]; ring⟩, map_sub, map_smul, lam_low z (by simp; omega), lam_low z (by simp; omega), coeff_X_pow, coeff_X_pow,
      if_neg (by omega), smul_zero, CharTwo.sub_eq_add, zero_add]
    exact if_congr (by omega) rfl rfl
theorem XP_gram (z : F) (i) (hi : i < 16) (j) (hj : j < 16) : lam z (XP i * XP j) = if i ||| j = 15 then 1 else 0 := by
  have : ∀ i < 16, ∀ j < 16, (∑ s ∈ range 16, ∑ t ∈ range 16, if (xb.getD i 0).testBit s ∧ (xb.getD j 0).testBit t ∧ (s + t = 15 ∨ s + t = 30) then 1 else 0) % 2
    = if i ||| j = 15 then 1 else 0 := by decide +kernel
  have := congrArg (Nat.cast (R := F)) (this i hi j hj)
  simp only [← CharP.cast_eq_mod F 2, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at this
  rw [← this, XP_bits i hi, XP_bits j hj, ofB, ofB, sum_mul_sum]
  simp only [map_sum]
  refine sum_congr rfl fun s a => sum_congr rfl fun t b => ?_
  have := mem_range.mp a; have := mem_range.mp b
  by_cases p : (xb.getD i 0).testBit s <;> by_cases q : (xb.getD j 0).testBit t <;> simp only [p, q, if_true, true_and, false_and, and_false, Bool.false_eq_true, if_false, mul_zero, zero_mul, map_zero]
  rw [← pow_add, lam_X z (by omega)]
/-- Lagrange values on m distinct points -/
noncomputable def radL {K : Type} [Field K] (om : ℕ → K) (a : ℕ → ℕ → K) : Rad K := ⟨om, a, fun m x d => ∏ e ∈ (range m).erase d, (x - om e) * (om d - om e)⁻¹⟩
theorem radL_ok {K : Type} [Field K] {om : ℕ → K} {a m} (i : Set.InjOn om (range m)) (s : ∑ d ∈ range m, a m d = 1) (n : ∀ d < m, a m d ≠ 0) : (radL om a).OK m :=
  ⟨s, fun d l => ⟨n d l, by
    have := Deg.prod ((range m).erase d) (f := fun e x => (x - om e) * (om d - om e)⁻¹) fun e _ => (Deg.id.sub (Deg.const _)).mulc _
    rwa [card_erase_of_mem (mem_range.mpr l), card_range] at this, fun e k => by
    simp only [radL]; split_ifs with y
    · subst y; exact prod_eq_one fun j m => mul_inv_cancel₀ (sub_ne_zero.mpr fun z => (mem_erase.mp m).1 (i (mem_coe.mpr (mem_erase.mp m).2) (by simpa using l) z.symm))
    · exact prod_eq_zero (i := e) (by simp [k, Ne.symm y]) (by simp)⟩⟩
/-- shape (n, w, H, rho, A, t, gq): the seed round and the query round err at most 2^-132 -/
def nlOK (n w H ρ A t gq : ℕ) : Prop := 16 * H + 3 * (ρ - 1) + 1 ≤ A ∧ t ∣ n ∧ n ≤ 2 ^ 16 ∧ w ^ ρ * n.choose (16 * H + 2 * (ρ - 1) + 1) * 2 ^ 132 ≤ (2 ^ 64) ^ ρ * (A - ρ).choose (16 * H + (ρ - 1)) ∧
  ((max A (16 * H + 127 + (ρ - 1)) - 1) ^ t * 2 ^ 128 + t * n ^ t) * 2 ^ 132 ≤ 2 ^ gq * (n ^ t * 2 ^ 128)
theorem nl_shapes : nlOK 31744 332 99 173 2151 31 12 ∧ nlOK 53248 332 98 201 2225 26 13 ∧ nlOK 53248 332 98 193 2347 26 15 ∧ nlOK 47104 332 56 133 1293 23 13 ∧
    nlOK 53248 644 95 202 2156 26 12 ∧ nlOK 53248 1268 93 201 2153 26 12 := by
  simp only [nlOK, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
#print axioms nl_shapes
#print axioms XP_gram
#print axioms XP_comp
end TowerProofs
