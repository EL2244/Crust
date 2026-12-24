import TowerProofs.UniqueDecodingLevels
import TowerProofs.ComputableVerifierSound
import TowerProofs.NodeIndexMaps
/-! Succinct forms and index maps: bit reversal, pushed weights, column weights, the split of a block, the closing product of ACC. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP IndexMaps
section Suc
variable {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]
theorem brev_bit : ∀ n x i, (brev n x).testBit i = (decide (i < n) && x.testBit (n - 1 - i))
  | 0, _, _ => by simp [brev]
  | n + 1, x, i => by
    have lt : brev n (x / 2) < 2 ^ n := Nat.lt_pow_two_of_testBit _ fun j h => by simp [brev_bit n, not_lt.mpr h]
    rw [brev, mul_comm, Nat.testBit_two_pow_mul_add _ lt, brev_bit n]
    rcases lt_trichotomy i n with h | rfl | h
    · simp [h, Nat.lt_succ_of_lt h, ← Nat.testBit_succ, show n - 1 - i + 1 = n - i by omega]
    · simp
    · have : (x % 2).testBit (i - n) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ two_pos) (Nat.le_self_pow (by omega) 2))
      simp [this, not_lt.mpr h.le, show ¬ i < n + 1 by omega]
theorem brev_lt (n x) : brev n x < 2 ^ n := Nat.lt_pow_two_of_testBit _ fun j h => by simp [brev_bit, not_lt.mpr h]
theorem brev_brev {n x} (h : x < 2 ^ n) : brev n (brev n x) = x := Nat.eq_of_testBit_eq fun i => by
  rw [brev_bit, brev_bit]
  by_cases l : i < n
  · simp [l, show n - 1 - (n - 1 - i) = i by omega, show n - 1 - i < n by omega]
  · simp [l, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp l)))]
theorem sum_brev (n) (f : ℕ → K) : ∑ j ∈ range (2 ^ n), f (brev n j) = ∑ j ∈ range (2 ^ n), f j :=
  sum_nbij' (brev n) (brev n) (fun _ _ => by simpa using brev_lt _ _) (fun _ _ => by simpa using brev_lt _ _)
    (fun _ h => brev_brev (by simpa using h)) (fun _ h => brev_brev (by simpa using h)) fun _ _ => rfl
theorem eqT_app : ∀ (a b : List K) (i), eqT (a ++ b) i = eqT a (i % 2 ^ a.length) * eqT b (i / 2 ^ a.length)
  | [], b, i => by simp [eqT, Nat.mod_one]
  | x :: a, b, i => by
    simp only [List.cons_append, eqT, eqT_app a, List.length_cons, pow_succ']
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, mul_assoc]
theorem eqT_add (a b : List K) {n i} (l : a.length = n) (h : i < 2 ^ n) (j) : eqT (a ++ b) (i + 2 ^ n * j) = eqT a i * eqT b j := by
  rw [eqT_app, l, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]
/-- the code's eqt (first coin = top bit) -/
theorem eqT_rev : ∀ (r : List K) (i), i < 2 ^ r.length → eqT r.reverse (brev r.length i) = eqT r i
  | [], i, h => by simp_all [brev]
  | x :: r, i, h => by
    rw [List.reverse_cons, List.length_cons, brev, add_comm, mul_comm, eqT_add _ _ (by simp) (brev_lt _ _), eqT_rev r _ (by rw [List.length_cons, pow_succ] at h; omega)]
    simp [eqT, mul_comm]
/-- the literal evaluator of a pushed weight -/
theorem push_ext {ι : Type} (I : Finset ι) (co : ι → K) (pl n j) : Ext n (fun r => ∑ x ∈ I, co x ^ 2 ^ j * rd1 n (eqT r) (pl x)) fun J => push I co pl J ^ 2 ^ j := fun r h => by
  rw [mle_eq, ip_comm, h]; dsimp only; rw [← ip_push']; congr; funext J
  simp only [push, fr_sum]; exact sum_congr rfl fun _ _ => by split_ifs <;> simp
theorem eq_dot (j) {a r : List K} (h : r.length = a.length) : ∑ i ∈ range (2 ^ a.length), eqT a i ^ 2 ^ j * eqT r i = tenE j (eqP a) r := by
  rw [eqP_ext j h, mle_eq, ip_comm, h]; rfl
/-- the weight of a column -/
theorem ge_ext (cb : ℕ → K) (n k nv) {x} (h : x < 2 ^ 32) : Ext nv (tenE 0 ((List.range nv).map fun b => (1, om cb (x / 2 ^ b)))) ((rs cb n k nv).gen x) := fun r l => by
  rw [tenE_eq _ _ _ (by simpa using l)]; congr; funext I
  have : ∀ nv (f : ℕ → K) I, ten ((List.range nv).map fun b => (1, f b)) I = ∏ b ∈ range nv, if I.testBit b then f b else 1 := fun nv => by
    induction nv with
    | zero => simp [ten]
    | succ n ih =>
      intro f I; rw [List.range_succ_eq_map, List.map_cons, List.map_map, ten, prod_range_succ', mul_comm]
      exact congrArg₂ _ ((ih (fun b => f (b + 1)) _).trans (by simp only [Nat.testBit_succ])) (by rcases Nat.mod_two_eq_zero_or_one I with e | e <;> simp [e])
  simp only [this, rs, if_pos h, pow_zero, pow_one]
def uOf (g c : ℕ) : ℕ := brev 3 (g / 8) + 2 ^ 3 * (brev 2 (c / 8) + 2 ^ 2 * (brev 3 (g % 8) + 2 ^ 3 * brev 3 (c % 8)))
theorem u_bij : (∀ u < 2048, ug u < 64 ∧ uc u < 32 ∧ uOf (ug u) (uc u) = u) ∧ ∀ g < 64, ∀ c < 32, uOf g c < 2048 ∧ ug (uOf g c) = g ∧ uc (uOf g c) = c := by decide +kernel
def split : Split K where
  ug := ug
  uc := uc
  xg := (pick 0 · [7, 6, 5, 2, 1, 0])
  xc := (pick 0 · [10, 9, 8, 4, 3])
  eq r h F := by
    simp only [mle_eq, ip, h, mul_sum]; rw [← sum_product']
    refine (sum_nbij' (fun p => uOf p.2 p.1) (fun u => (uc u, ug u)) (fun p m => ?_) (fun u m => ?_) (fun p m => ?_) (fun u m => ?_) fun p m => ?_).symm <;>
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, mem_product, mem_range] at m ⊢
    · exact (u_bij.2 _ m.2 _ m.1).1
    · exact ⟨(u_bij.1 u m).2.1, (u_bij.1 u m).1⟩
    · rw [(u_bij.2 _ m.2 _ m.1).2.1, (u_bij.2 _ m.2 _ m.1).2.2]
    · exact (u_bij.1 u m).2.2
    rw [(u_bij.2 _ m.2 _ m.1).2.1, (u_bij.2 _ m.2 _ m.1).2.2, ← mul_assoc]; congr 1
    match r, h with
    | [a, b, c, d, e, f, g, h, i, j, k], _ =>
      have e1 := eqT_app [k, j, i] [e, d] p.1; have e2 := eqT_app [h, g, f] [c, b, a] p.2
      rw [← eqT_rev [k, j, i] _ (Nat.mod_lt _ (by positivity)), ← eqT_rev [e, d] _ (by simp; omega)] at e1
      rw [← eqT_rev [h, g, f] _ (Nat.mod_lt _ (by positivity)), ← eqT_rev [c, b, a] _ (by simp; omega)] at e2
      have e3 := eqT_add [a, b, c] ([d, e] ++ ([f, g, h] ++ [i, j, k])) (n := 3) rfl (brev_lt 3 (p.2 / 8)) (brev 2 (p.1 / 8) + 2 ^ 2 * (brev 3 (p.2 % 8) + 2 ^ 3 * brev 3 (p.1 % 8)))
      rw [eqT_add [d, e] _ (n := 2) rfl (brev_lt 2 _), eqT_add [f, g, h] _ (n := 3) rfl (brev_lt 3 _)] at e3
      exact (congrArg₂ (· * ·) e1 e2).trans (Eq.trans (by simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.length_cons, List.length_nil]; ring) e3.symm)
/-- the product in K[Y]/(Y^3+Y+1) that closes ACC, as a recursion on three values -/
def gam {E : Type} [Field E] (B : Bridge K E) (lam : K) : List E → List K → ℕ → K
  | a :: l, r :: rs, k => ∑ i ∈ range 3, B.co i ((1 + a) * B.Y ^ k) * gam B lam l rs i + r * gam B lam l rs k
  | _, _, k => B.psi lam (B.Y ^ k)
theorem gam_ext {E : Type} [Field E] [CharP E 2] (B : Bridge K E) (lam) : ∀ (a : List E) k, Ext a.length (gam B lam a · k) fun j => B.psi lam (eqT a j * B.Y ^ k)
  | [], k, [], _ => by simp [gam, mle, eqT]
  | a :: l, k, r :: rs, h => by
    have ih := fun k => gam_ext B lam l k rs (by simpa using h)
    simp only at ih
    simp only [gam, ih, mle, ← folds_sum, folds_cons]
    rw [← mle, ← mle, ← mle_cmul, mle, mle, ← mle_add]; congr; funext j
    have e : (2 * j + 1) / 2 = j := by omega
    have p : ∀ x y, B.psi lam (x * y) = ∑ i ∈ range 3, B.co i y * B.psi lam (x * B.Y ^ i) := fun x y => by
      simp only [Bridge.psi, B.mul x y, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have s : ∀ x y, B.psi lam x - B.psi lam y = B.psi lam (x - y) := fun x y => by simp only [Bridge.psi, map_sub, mul_sub, sum_sub_distrib]
    simp only [fold, eqT, e, s, ← p, Nat.mul_mod_right, Nat.mul_add_mod, Nat.one_mod, if_true, one_ne_zero, if_false, Nat.mul_div_cancel_left _ two_pos, CharTwo.sub_eq_add (R := E)]
    congr 2
    · ring
    · congr 1; linear_combination -(a * eqT l j * B.Y ^ k) * CharTwo.two_eq_zero (R := E)
open Classical Polynomial in
/-- 32 independent elements fixed by the 32nd Frobenius power are a basis of all fixed elements -/
theorem span_of_indep {TF : ℕ → K} (h : Indep TF) (f : ∀ c < 32, TF c ^ 2 ^ 32 = TF c) :
    ∃ cd : K → ℕ → K, (∀ a c, Bit (cd a c)) ∧ ∀ a, a ^ 2 ^ 32 = a → a = ∑ c ∈ range 32, TF c * cd a c := by
  have key : ∀ a : K, ∃ T : Finset (Fin 32), a ^ 2 ^ 32 = a → a = ∑ i ∈ T, TF i := fun a => by
    by_contra n; push Not at n
    generalize hN : 2 ^ 32 = N at n
    have N1 : 1 < N := by rw [← hN]; norm_num
    refine FiniteField.X_pow_card_sub_X_ne_zero K N1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (insert a (univ.image fun T : Finset (Fin 32) => ∑ i ∈ T, TF i)) ?_ ?_)
    · simp only [mem_insert, mem_image, mem_univ, true_and, eval_sub, eval_pow, eval_X, sub_eq_zero]
      rintro _ (rfl | ⟨T, rfl⟩)
      · exact (n ∅).1
      · rw [← hN, fr_sum]; exact sum_congr rfl fun i _ => f i i.2
    · rw [card_insert_of_notMem (by simpa using fun T => (n T).2.symm), card_image_of_injective _ h, card_univ, Fintype.card_finset, Fintype.card_fin, hN,
        FiniteField.X_pow_card_sub_X_natDegree_eq K N1]; omega
  choose T hT using key
  refine ⟨fun a c => if ∃ i ∈ T a, i.1 = c then 1 else 0, fun a c => by by_cases e : ∃ i ∈ T a, i.1 = c <;> simp only [e, Bit] <;> simp, fun a e => (hT a e).trans ?_⟩
  rw [← Fin.sum_univ_eq_sum_range (fun c => TF c * if ∃ i ∈ T a, i.1 = c then 1 else 0)]
  simp [Fin.val_inj]
theorem indep_of_dual {TF : ℕ → K} (φ : Fin 32 → K →+ K) (h : ∀ i c : Fin 32, φ i (TF c) = if c = i then 1 else 0) : Indep TF := fun S T e => by
  ext i; have := congrArg (φ i) e
  simp only [map_sum, h, sum_ite_eq', mem_univ] at this
  by_cases a : i ∈ S <;> by_cases b : i ∈ T <;> simp_all
theorem lc_ok {cb RV TH : ℕ → K} (h : Cantor cb) (a : RV 0 + RV 1 + RV 2 + RV 3 = 1)
    (b : ∀ i < 4, ∀ k < 4, ∀ l < 4, ∑ j ∈ range 8, (TH i * (RV k * RV l)) ^ 2 ^ j = if k = i ∧ l = i then 1 else 0) : (LC.mk (om cb) RV TH).OK :=
  ⟨fun _ x => lag_norm h _ _ (m := 7) (by norm_num) x, fun _ x => lag_norm h _ _ (m := 8) (by norm_num) x, by simpa [sum_range_succ] using a, by convert b⟩
end Suc
#print axioms gam_ext
end TowerProofs
