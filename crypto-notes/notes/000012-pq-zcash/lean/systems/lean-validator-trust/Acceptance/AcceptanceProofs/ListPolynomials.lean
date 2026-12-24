import Acceptance.WalletRows.HonestProver
import Authority.AuthorityProofs.DeviceCoordinates
import Validator.ValidatorProofs.WordChecks
import Validator.ValidatorProofs.LeafBasis
/-! Lists as polynomials, coordinates from values. -/
open Finset Polynomial Module
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.SealProver
open ApprovalWords
noncomputable def toP (l : List F) : F[X] := l.foldr (fun a r => C a + X * r) 0
theorem toP_cons (a l) : toP (a :: l) = C a + X * toP l := rfl
theorem toP_add : ∀ p q, toP (padd p q) = toP p + toP q
  | a :: p, b :: q => by rw [padd, toP_cons, toP_cons, toP_cons, toP_add p q, C_add]; ring
  | [], q => by rw [padd]; exact (zero_add _).symm
  | a :: p, [] => (add_zero _).symm
theorem toP_map (c : F) : ∀ p : List F, toP (p.map (c * ·)) = C c * toP p
  | [] => (mul_zero _).symm
  | a :: p => by rw [List.map_cons, toP_cons, toP_cons, toP_map c p, C_mul]; ring
theorem toP_mul (q) : ∀ p, toP (pmul p q) = toP p * toP q
  | [] => (zero_mul _).symm
  | a :: p => by rw [pmul, List.foldr_cons, toP_add, toP_map, toP_cons, ← pmul, toP_mul q p, toP_cons, C_0]; ring
theorem toP_sum (f) : ∀ n, toP (psum f n) = ∑ i ∈ range n, toP (f i)
  | 0 => rfl
  | n + 1 => by rw [psum, toP_add, toP_sum f n, sum_range_succ]
theorem toP_one : toP [1] = 1 := by simp [toP]
theorem toP_sL : ∀ n, toP (sL n) = (sP n).map (algebraMap F2 F)
  | 0 => by simp [sL, sP, toP]
  | n + 1 => by rw [sL, toP_add, toP_mul, toP_sL n, sP, Polynomial.map_add, Polynomial.map_pow, sq]
theorem toP_XL (j) : ∀ n, toP (XL j n) = (∏ b ∈ range n, if j.testBit b then sP b else 1).map (algebraMap F2 F)
  | 0 => by simp [XL, toP]
  | n + 1 => by rw [XL, prod_range_succ, Polynomial.map_mul, ← toP_XL j n]; split <;> simp [toP_mul, toP_sL]
theorem toP_X {j} (h : j < 2 ^ 13) : toP (XL j 13) = Xr F j := by rw [toP_XL, ← Xp_eq h]
theorem toP_nv {n} (h : n ≤ 2 ^ 13) (a) : toP (nvL n a) = nvP n a := by
  rw [nvL, toP_sum]; exact sum_congr rfl fun i m => by rw [toP_map, toP_X (by have := mem_range.1 m; omega)]
theorem pev_eq (y) : ∀ p, pev p y = (toP p).eval y
  | [] => eval_zero.symm
  | a :: p => by rw [pev, List.foldr_cons, ← pev, pev_eq y p, toP_cons]; simp
theorem toP_coeff : ∀ l k, (toP l).coeff k = l.getD k 0
  | [], _ => by simp [toP]
  | a :: l, 0 => by simp [toP_cons]
  | a :: l, k + 1 => by simp [toP_cons, toP_coeff l k, coeff_C_succ]
theorem red_ok {M} (m : (toP M).Monic) (d : (toP M).natDegree = 640) : ∀ l, (toP (red M l)).degree < (640 : ℕ) ∧ toP M ∣ toP (red M l) - toP l
  | [] => ⟨WithBot.bot_lt_coe _, by simp [red]⟩
  | a :: l => by
    obtain ⟨u, v⟩ := red_ok m d l
    rw [degree_lt_iff_coeff_zero] at u ⊢
    refine ⟨fun k h => by rw [toP_coeff, red, List.getD_eq_default _ _ ((List.length_take_le _ _).trans h)], ?_⟩
    have : toP (red M (a :: l)) = toP (a :: red M l) + C ((toP (a :: red M l)).coeff 640) * toP M := by
      rw [toP_coeff, ← toP_map, ← toP_add]
      ext k
      by_cases h : k < 640
      · simp only [toP_coeff, red, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]
      · rw [toP_coeff, red, List.getD_eq_default _ _ ((List.length_take_le _ _).trans (not_lt.1 h)), toP_add, toP_map, ← toP_coeff, coeff_add, coeff_C_mul]
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        by_cases e : k = 639
        · rw [e, show (toP M).coeff (639 + 1) = 1 from (congrArg _ d.symm).trans m.coeff_natDegree, mul_one, CharTwo.add_self_eq_zero]
        · rw [coeff_eq_zero_of_natDegree_lt (p := toP M) (by omega), mul_zero, add_zero, toP_cons, coeff_add, coeff_C_succ, coeff_X_mul, u _ (by omega), add_zero]
    rw [this, toP_cons, toP_cons, add_sub_right_comm, add_sub_add_left_eq_sub, ← mul_sub]
    exact dvd_add (v.mul_left _) (dvd_mul_left _ _)
theorem fit_eq {n} (h : n ≤ 16) {P : F[X]} (d : P.degree < (2 ^ n : ℕ)) {f} (e : ∀ p < 2 ^ n, f p = P.eval (wt p)) {g} (l : g < 2 ^ n) : (fit n f)[g]! = cf F g P := by
  have b : 0 + 2 ^ n ≤ 2 ^ 16 := by simpa using Nat.pow_le_pow_right two_pos h
  rw [← cf_nvP l ((fit n f)[·]!)]
  refine congrArg _ (Polynomial.eq_of_degrees_lt_of_eval_index_eq (range (2 ^ n)) (wt_injOn (by omega)) (by rw [card_range]; exact nov_deg _ _) (by rwa [card_range]) fun p m => ?_)
  rw [mem_range] at m
  have := ico_at b (tab (2 ^ n) f) (fun e l => by simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt l]) m
  rw [tab_get _ m, zero_add] at this
  rw [eval_nvP, ← e p m]; exact this
theorem nv_fit {n k : ℕ} (h : n ≤ 16) (l : k ≤ 2 ^ n) {P : F[X]} (d : P.degree < k) {f} (e : ∀ p < 2 ^ n, f p = P.eval (wt p)) {a} (u : ∀ i < k, a i = (fit n f)[i]!) :
    nvP k a = P := (sum_congr rfl fun i m => by
  rw [u i (mem_range.1 m), fit_eq h (d.trans_le (Nat.cast_le.2 l)) e ((mem_range.1 m).trans_le l)]).trans (nov_expand d).symm
end ByteValidator.SealProver
