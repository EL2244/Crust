import HashSignerSecurity.PoissonBounds
/-! Figures of the security bounds, checked by the kernel. -/
open Finset BigOperators
namespace HashSigs.Cover
set_option exponentiation.threshold 30000

theorem X_rat : X1 (2 ^ 64) (1 / 2 ^ 64) 256 23 ≤ 4087 / 10000 / 2 ^ 128 := by
  have := X1_le 1 23 60 (by norm_num) (by norm_num) (by norm_num) (4087 / 10000 / 2 ^ 128)
    (by decide +kernel)
  rw [one_mul] at this; push_cast at this; exact_mod_cast this

theorem X2_rat : X2 (2 ^ 64) (1 / 2 ^ 64) 256 23 ≤ 86 / 100 / 2 ^ 229 := by
  have := X2_le 23 (86 / 100 / 2 ^ 229) (by decide +kernel)
  push_cast at this; exact_mod_cast this

theorem rat_rpow (r : ℚ) (a b : ℕ) (hb : b ≠ 0) (h : r ^ b * 2 ^ a ≤ 1) :
    (r : ℝ) ≤ (2 : ℝ) ^ (-((a : ℝ) / b)) := le_two_rpow _ a b hb (by exact_mod_cast h)
theorem rpow_rat (r : ℚ) (hr : 0 ≤ r) (a b : ℕ) (hb : b ≠ 0) (h : 1 ≤ r ^ b * 2 ^ a) :
    (2 : ℝ) ^ (-((a : ℝ) / b)) ≤ r := two_rpow_le _ (by exact_mod_cast hr) a b hb (by exact_mod_cast h)

theorem X_digit : X1 (2 ^ 64) (1 / 2 ^ 64) 256 23 ≤ (2 : ℝ) ^ (-129.29 : ℝ) := by
  have := rat_rpow (4087 / 10000 / 2 ^ 128) 12929 100 (by norm_num) (by decide +kernel)
  refine X_rat.trans ?_
  convert this using 2 <;> norm_num

theorem X_digit_lower : (2 : ℝ) ^ (-129.30 : ℝ) ≤ X1 (2 ^ 64) (1 / 2 ^ 64) 256 23 := by
  have h1 := rpow_rat (407 / 1000 / 2 ^ 128) (by positivity) 1293 10 (by norm_num) (by decide +kernel)
  have h2 : (407 / 1000 / 2 ^ 128 : ℚ) ≤ 3678 / 10000 * s1 (999999 / 1000000) 23 60 := by decide +kernel
  have h3 := le_bin (2 ^ 64) 60 (1 / 2 ^ 64) (999999 / 1000000) (3678 / 10000) (fun g => e1 256 g ^ 23)
    (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      have a := Real.exp_neg_one_gt_d9
      have b := Real.add_one_le_exp (-(1 / 100000))
      calc _ ≤ Real.exp (-1) * Real.exp (-(1 / 100000)) := by nlinarith
        _ ≤ _ := by rw [← Real.exp_add]; gcongr; norm_num)
    (fun g => pow_nonneg (e1_mem g).1 _)
  have h4 := (Rat.cast_le (K := ℝ)).2 h2
  refine le_trans (le_of_eq ?_) (h1.trans (h4.trans (le_trans (le_of_eq ?_) h3)))
  · congr 1; norm_num
  · simp only [s1, e1]; push_cast; rfl

theorem X2_digit : X2 (2 ^ 64) (1 / 2 ^ 64) 256 23 ≤ (2 : ℝ) ^ (-229.2 : ℝ) := by
  have := rat_rpow (86 / 100 / 2 ^ 229) 2292 10 (by norm_num) (by decide +kernel)
  refine X2_rat.trans ?_
  convert this using 2 <;> norm_num

/-- X past the limit (Q = 2^65, 2^66, 2^68) and with 30 trees. -/
theorem X_more : X1 (2 * 2 ^ 64) (1 / 2 ^ 64) 256 23 ≤ (2 : ℝ) ^ (-119.59 : ℝ) ∧
    X1 (4 * 2 ^ 64) (1 / 2 ^ 64) 256 23 ≤ (2 : ℝ) ^ (-108.3 : ℝ) ∧
    X1 (16 * 2 ^ 64) (1 / 2 ^ 64) 256 23 ≤ (2 : ℝ) ^ (-80.29 : ℝ) ∧
    X1 (1 * 2 ^ 64) (1 / 2 ^ 64) 256 30 ≤ (2 : ℝ) ^ (-161.4 : ℝ) := by
  refine ⟨(X1_le 2 23 70 (by norm_num) (by norm_num) (by norm_num) (6643 / 10000 / 2 ^ 119)
      (by decide +kernel)).trans ?_,
    (X1_le 4 23 80 (by norm_num) (by norm_num) (by norm_num) (8122 / 10000 / 2 ^ 108)
      (by decide +kernel)).trans ?_,
    (X1_le 16 23 120 (by norm_num) (by norm_num) (by norm_num) (8179 / 10000 / 2 ^ 80)
      (by decide +kernel)).trans ?_,
    (X1_le 1 30 70 (by norm_num) (by norm_num) (by norm_num) (7578 / 10000 / 2 ^ 161)
      (by decide +kernel)).trans ?_⟩
  · refine (rat_rpow _ 11959 100 (by norm_num) (by decide +kernel)).trans (le_of_eq ?_); congr 1; norm_num
  · refine (rat_rpow _ 1083 10 (by norm_num) (by decide +kernel)).trans (le_of_eq ?_); congr 1; norm_num
  · refine (rat_rpow _ 8029 100 (by norm_num) (by decide +kernel)).trans (le_of_eq ?_); congr 1; norm_num
  · refine (rat_rpow _ 1614 10 (by norm_num) (by decide +kernel)).trans (le_of_eq ?_); congr 1; norm_num

theorem X_lt : X1 (2 ^ 64) (1 / 2 ^ 64) 256 23 < 1 / 2 ^ 127 := X_rat.trans_lt (by norm_num)

theorem excess_rat (N : ℝ) (h0 : 0 ≤ N) (hN : N ≤ 2 ^ 30) :
    N * (1 / 2 ^ 64) * X2 (2 ^ 64) (1 / 2 ^ 64) 256 23 / (4 * (1 / 2 ^ 127 - X1 (2 ^ 64) (1 / 2 ^ 64) 256 23))
      ≤ 55 / 100 / 2 ^ 137 := by
  have a := X_rat
  have b := X2_rat
  have c := X_lt
  rw [div_le_iff₀ (by linarith)]
  calc _ ≤ N * (1 / 2 ^ 64) * (86 / 100 / 2 ^ 229) := by gcongr
    _ ≤ 2 ^ 30 * (1 / 2 ^ 64) * (86 / 100 / 2 ^ 229) := by gcongr
    _ ≤ 55 / 100 / 2 ^ 137 * (4 * (1 / 2 ^ 127 - 4087 / 10000 / 2 ^ 128)) := by norm_num
    _ ≤ _ := by gcongr

theorem excess_digit : (55 / 100 / 2 ^ 137 : ℝ) ≤ (2 : ℝ) ^ (-137.8 : ℝ) := by
  have := rat_rpow (55 / 100 / 2 ^ 137) 1378 10 (by norm_num) (by decide +kernel)
  convert this using 2 <;> norm_num

/-- The value of ε_2: at most 2^30 keys, 2^64 indices, 23 trees of 256 leaves, 2^64 digests a key. -/
theorem eps2_rat {I J Out : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype Out]
    {Q : ℕ} (hQ : Q = 2 ^ 64) (hI : crd I = 2 ^ 64) (hJ : crd J = 256)
    (π : Out → I × (Fin 23 → J)) (hπ : Bal π) (U : Type) [Fintype U] [DecidableEq U] (hU : crd U ≤ 2 ^ 30) :
    𝔼 L : U → Fin Q → Out, max (1 / 2 ^ 127)
        (⨆ u, pr fun D => ∀ i, ∃ j, (π (L u j)).1 = (π D).1 ∧ (π (L u j)).2 i = (π D).2 i) ≤
      1 / 2 ^ 127 + 55 / 100 / 2 ^ 137 := by
  have : Nonempty I := Fintype.card_pos_iff.1 (by
    have : (0 : ℝ) < crd I := by rw [hI]; positivity
    exact_mod_cast this)
  have : Nonempty J := Fintype.card_pos_iff.1 (by
    have : (0 : ℝ) < crd J := by rw [hJ]; positivity
    exact_mod_cast this)
  have h := cover_lemma_bal (Q := Q) π hπ U (1 / 2 ^ 127) (by rw [hI, hJ, hQ]; exact X_lt)
  refine h.trans ?_
  rw [hI, hJ, hQ]
  exact add_le_add_right (excess_rat _ (by positivity) hU) _

theorem eps2_digit {I J Out : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype Out]
    {Q : ℕ} (hQ : Q = 2 ^ 64) (hI : crd I = 2 ^ 64) (hJ : crd J = 256)
    (π : Out → I × (Fin 23 → J)) (hπ : Bal π) (U : Type) [Fintype U] [DecidableEq U] (hU : crd U ≤ 2 ^ 30) :
    𝔼 L : U → Fin Q → Out, max (1 / 2 ^ 127)
        (⨆ u, pr fun D => ∀ i, ∃ j, (π (L u j)).1 = (π D).1 ∧ (π (L u j)).2 i = (π D).2 i) ≤
      1 / 2 ^ 127 + (2 : ℝ) ^ (-137.8 : ℝ) :=
  (eps2_rat hQ hI hJ π hπ U hU).trans (add_le_add_right excess_digit _)

theorem phi_digit : (5 * (2 ^ 30) ^ 2 / 2 ^ 257 : ℝ) < 1 / 2 ^ 194 := by norm_num

theorem e2_up : (2 : ℝ) ^ (-137.8 : ℝ) ≤ 1 / 2 ^ 137 := by
  have := rpow_rat (1 / 2 ^ 137) (by positivity) 1378 10 (by norm_num) (by decide +kernel)
  convert this using 2 <;> norm_num

theorem two_pow_sub (n : ℕ) (x : ℝ) (hx : x = n - 1 / 100) : (2 : ℝ) ^ x ≤ 2 ^ n * (994 / 1000) := by
  have := rpow_rat (994 / 1000) (by norm_num) 1 100 (by norm_num) (by decide +kernel)
  rw [hx, sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast]
  gcongr
  convert this using 2 <;> norm_num

/-- Below 2^126.99 evaluations the classical bound is under 1. -/
theorem bits_classical (c e1 e2 φ : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ (2 : ℝ) ^ (126.99 : ℝ)) (h1 : e1 ≤ 1 / 2 ^ 192)
    (h2 : e2 ≤ 1 / 2 ^ 127 + (2 : ℝ) ^ (-137.8 : ℝ)) (hφ : φ ≤ 1 / 2 ^ 194) : c * (e1 + e2) + φ < 1 := by
  have a := two_pow_sub 127 126.99 (by norm_num)
  have b := e2_up
  calc _ ≤ c * (1 / 2 ^ 192 + (1 / 2 ^ 127 + 1 / 2 ^ 137)) + 1 / 2 ^ 194 := by gcongr; linarith
    _ ≤ 2 ^ 127 * (994 / 1000) * (1 / 2 ^ 192 + (1 / 2 ^ 127 + 1 / 2 ^ 137)) + 1 / 2 ^ 194 := by
      gcongr; linarith
    _ < 1 := by norm_num

/-- Below 2^62.49 queries (and 2^100 evaluations) the right side of the quantum forgery bound is under 1. -/
theorem bits_quantum (q c e1 e2 φ : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ (2 : ℝ) ^ (62.49 : ℝ)) (hc0 : 0 ≤ c)
    (hc : c ≤ 2 ^ 100) (h1 : e1 ≤ 1 / 2 ^ 192) (h2 : e2 ≤ 1 / 2 ^ 127 + (2 : ℝ) ^ (-137.8 : ℝ))
    (hφ : φ ≤ 1 / 2 ^ 194) : 2 * q * (√e1 + √e2) + √(c * (e1 + e2) + φ) < 1 := by
  have b := e2_up
  have a : (2 : ℝ) ^ (62.49 : ℝ) ≤ 2 ^ 63 * (7023 / 10000) := by
    have := rpow_rat (7023 / 10000) (by norm_num) 51 100 (by norm_num) (by decide +kernel)
    rw [show (62.49 : ℝ) = (63 : ℕ) + -(51 / 100) by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_natCast]
    gcongr
    convert this using 2 <;> norm_num
  have s1 : √e1 ≤ 1 / 2 ^ 96 := Real.sqrt_le_iff.2 ⟨by positivity, h1.trans (by norm_num)⟩
  have s2 : √e2 ≤ 1416 / 1000 / 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by positivity, by
    refine (h2.trans (add_le_add_right b _)).trans (by norm_num)⟩
  have s3 : √(c * (e1 + e2) + φ) ≤ 1 / 2 ^ 13 := Real.sqrt_le_iff.2 ⟨by positivity, by
    calc _ ≤ c * (1 / 2 ^ 192 + (1 / 2 ^ 127 + 1 / 2 ^ 137)) + 1 / 2 ^ 194 := by gcongr; linarith
      _ ≤ 2 ^ 100 * (1 / 2 ^ 192 + (1 / 2 ^ 127 + 1 / 2 ^ 137)) + 1 / 2 ^ 194 := by gcongr
      _ ≤ _ := by norm_num⟩
  calc _ ≤ 2 * (2 ^ 63 * (7023 / 10000)) * (1 / 2 ^ 96 + 1416 / 1000 / 2 ^ 64) + (1 / 2 ^ 13 : ℝ) := by
        gcongr; linarith
    _ < 1 := by norm_num
end HashSigs.Cover
