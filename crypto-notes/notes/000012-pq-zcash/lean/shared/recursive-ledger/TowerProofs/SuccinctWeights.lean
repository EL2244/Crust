import TowerProofs.KeccakLaneJoin
import TowerProofs.FixedNode
/-! The code's succinct weights are the exact extensions: conj (lane, skip layers, plain layers), omega, kappa, public words. et = the code's eqt (first coin on top). -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP IndexMaps
variable {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]
def et (r : List K) (i : ℕ) : K := eqT r.reverse i
/-- prod (a_i^(2^j) + b_i + 1) -/
def ee (j : ℕ) (a b : List K) : K := tenE j (eqP a) b
theorem eqT_big : ∀ (r : List K) (i), 2 ^ r.length ≤ i → eqT r i = 0
  | [], i, h => by simp at h; simp [eqT]; omega
  | x :: r, i, h => by rw [eqT, eqT_big r _ (by rw [List.length_cons, pow_succ] at h; omega), mul_zero]
theorem rd1_eq {n} {r : List K} (h : r.length = n) (o) : rd1 n (eqT r) o = o.elim 0 (eqT r) := by
  cases o with
  | none => rfl
  | some q => simp only [rd1, rd, Option.elim]; split_ifs with l; exacts [rfl, (eqT_big _ _ (by rw [h]; omega)).symm]
theorem sum_et (a : List K) {n} (h : a.length = n) (F : K → ℕ → K) : ∑ i ∈ range (2 ^ n), F (eqT a i) (brev n i) = ∑ i ∈ range (2 ^ n), F (et a i) i := by
  subst h; rw [← sum_brev _ fun i => F (et a i) i]; exact sum_congr rfl fun i m => by rw [et, eqT_rev _ _ (mem_range.mp m)]
theorem ee_sum (j) {a b : List K} {n} (h : a.length = n) (l : b.length = n) : ∑ i ∈ range (2 ^ n), et a i ^ 2 ^ j * eqT b i = ee j a.reverse b := by
  have := eq_dot j (a := a.reverse) (r := b) (by simp [h, l]); rwa [List.length_reverse, h] at this
theorem sum_app (a b : List K) {m n} (h : a.length = m) (F : K → ℕ → K) : ∑ i ∈ range (2 ^ (m + n)), F (eqT (a ++ b) i) i =
    ∑ y ∈ range (2 ^ n), ∑ x ∈ range (2 ^ m), F (eqT a x * eqT b y) (x + 2 ^ m * y) := by
  rw [pow_add, sum_split]; exact sum_congr rfl fun y _ => sum_congr rfl fun x l => by rw [eqT_add _ _ h (mem_range.mp l)]
theorem dm {m x : ℕ} (h : x < m) (y) : (x + m * y) % m = x ∧ (x + m * y) / m = y :=
  ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h], by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, zero_add]⟩
def ic (p : List K) : List K := pick 0 p [1, 2, 3, 0, 4, 5, 6, 7, 8]
theorem blk_eq {g a al} (U) (p : List K) (l : 9 + g ≤ p.length) (h : a < 512) (k : al < 2 ^ g) : eqT p (blk g a al U) = eqT (ic p) a * (eqT ((p.drop 9).take g) al * eqT (p.drop (9 + g)) U) := by
    iterate 9 (obtain _ | ⟨_, p⟩ := p; (simp at l <;> omega))
    rename_i a0 a1 a2 a3 a4 a5 a6 a7 a8; rename' p => q
    have e1 := eqT_add [a0, a1, a2, a3, a4, a5, a6, a7, a8] q (n := 9) rfl (show a / 8 % 2 + 2 ^ 1 * (a % 8 + 2 ^ 3 * (a / 16)) < 2 ^ 9 by omega) (al + 2 ^ g * U)
    have e2 := eqT_add [a0] ([a1, a2, a3] ++ [a4, a5, a6, a7, a8]) (n := 1) rfl (show a / 8 % 2 < 2 ^ 1 by omega) (a % 8 + 2 ^ 3 * (a / 16))
    have e3 := eqT_add [a1, a2, a3] ([a0] ++ [a4, a5, a6, a7, a8]) (n := 3) rfl (show a % 8 < 2 ^ 3 by omega) (a / 8 % 2 + 2 ^ 1 * (a / 16))
    have e4 := eqT_add (q.take g) (q.drop g) (n := g) (by simp at l ⊢; omega) k U
    rw [eqT_add [a1, a2, a3] _ (n := 3) rfl (by omega)] at e2
    rw [eqT_add [a0] _ (n := 1) rfl (by omega), show a % 8 + 2 ^ 3 * (a / 8 % 2 + 2 ^ 1 * (a / 16)) = a by omega] at e3
    rw [List.take_append_drop] at e4
    rw [show blk g a al U = a / 8 % 2 + 2 ^ 1 * (a % 8 + 2 ^ 3 * (a / 16)) + 2 ^ 9 * (al + 2 ^ g * U) by unfold blk; omega, ← List.drop_drop]
    exact e1.trans (congrArg₂ _ (e2.trans ((mul_left_comm _ _ _).trans e3.symm)) e4)
def wKs (g C H ub : ℕ) (c rp : List K) (j : ℕ) (p : List K) : K := ee j rp.reverse ((p.drop 9).take g) * ee j (c.take 9).reverse (ic p) *
  ∑ u ∈ range (2 ^ (ub + 1)), et (c.drop 9) u ^ 2 ^ j * (unit C H 0 (4 * C) u).elim 0 (eqT (p.drop (9 + g)))
theorem brev_top : ∀ n y, y < 2 ^ (n + 1) → brev (n + 1) y = 2 * brev n (y % 2 ^ n) + y / 2 ^ n
  | 0, y, h => by simp [brev] at *; omega
  | n + 1, y, h => by
    rw [brev, brev_top n _ (by rw [pow_succ] at h; omega), brev, pow_succ' 2 n, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]; ring
theorem wK_ext {g C H ub nJ} {c rp : List K} (j) (hc : c.length = 10 + ub) (hr : rp.length = g) (n : 9 + g ≤ nJ) : Ext nJ (wKs g C H ub c rp j) fun J =>
    push (range (2 ^ (10 + ub)) ×ˢ range (2 ^ g)) (fun y => eqT c y.1 * eqT rp y.2) (fun y => plK g C H ub y.2 y.1) J ^ 2 ^ j := fun p l => by
  rw [← push_ext _ _ _ _ _ p l, wKs, ← ee_sum j hr (by simp; omega), ← ee_sum j (n := 9) (by simp; omega) rfl, ← sum_et rp hr fun x i => x ^ 2 ^ j * eqT _ i,
    ← sum_et (c.take 9) (by simp; omega) fun x i => x ^ 2 ^ j * eqT _ i, ← sum_et (c.drop 9) (by simp; omega) fun x i => x ^ 2 ^ j * (unit C H 0 (4 * C) i).elim 0 _]
  have := sum_app (c.take 9) (c.drop 9) (m := 9) (n := ub + 1) (by simp; omega) fun x i => ∑ k ∈ range (2 ^ g), (x * eqT rp k) ^ 2 ^ j * rd1 nJ (eqT p) (plK g C H ub k i)
  rw [List.take_append_drop, show 9 + (ub + 1) = 10 + ub by omega] at this
  simp only [sum_product, this, mul_sum, sum_mul]
  refine sum_congr rfl fun y m => sum_congr rfl fun x k => sum_congr rfl fun a _ => ?_
  rw [rd1_eq l, plK, pow_add 2 9, ← Nat.div_div_eq_div_mul, show 512 = 2 ^ 9 by norm_num, (dm (mem_range.mp k) y).1, (dm (mem_range.mp k) y).2, ← brev_top _ _ (mem_range.mp m)]
  cases unit C H 0 (4 * C) (brev (ub + 1) y) with
  | none => simp
  | some U => simp only [Option.map_some, Option.elim_some]; rw [blk_eq _ _ (by omega) (brev_lt 9 _) (brev_lt _ _)]; ring
/-- the part of a layer weight on group member, slot and tile; re = coins of the instance number E, top first -/
def wE (g neu : ℕ) (re b : List K) (j : ℕ) (p : List K) : K := ee j (re.drop (re.length - g)).reverse ((p.drop 9).take g) *
  (∑ s ∈ range (2 ^ b.length), et b s ^ 2 ^ j * eqT ((p.drop (9 + g)).take 2) s) * ∑ u ∈ range neu, et (re.take (re.length - g)) u ^ 2 ^ j * eqT (p.drop (11 + g)) u
theorem wE_eq {g neu} {re b p : List K} (j) {a} (ha : a < 512) (hg : g ≤ re.length) (hn : neu ≤ 2 ^ (re.length - g)) (hb : b.length ≤ 2) (l : 11 + g ≤ p.length) :
    ∑ s ∈ range (2 ^ b.length), ∑ E ∈ range (2 ^ re.length), (eqT b s * et re E) ^ 2 ^ j *
      (if E / 2 ^ g < neu then some (blk g a (E % 2 ^ g) (4 * (E / 2 ^ g) + brev b.length s)) else none).elim 0 (eqT p) = eqT (ic p) a * wE g neu re b j p := by
  have := fun F => sum_app (re.drop (re.length - g)).reverse (re.take (re.length - g)).reverse (m := g) (n := re.length - g) (by simp; omega) F
  rw [← List.reverse_append, List.take_append_drop, Nat.add_sub_cancel' hg] at this
  rw [wE, ← ee_sum j (n := g) (by simp; omega) (by simp; omega), ← sum_et b rfl fun x i => x ^ 2 ^ j * eqT _ i]
  simp only [mul_sum, sum_mul]; rw [sum_comm (s := range neu)]
  refine sum_congr rfl fun s _ => (this fun x E => (eqT b s * x) ^ 2 ^ j * (if E / 2 ^ g < neu then some (blk g a (E % 2 ^ g) (4 * (E / 2 ^ g) + brev b.length s)) else none).elim 0 (eqT p)).trans ?_
  rw [← sum_subset (range_mono hn) fun u _ m => sum_eq_zero fun x k => by rw [(dm (mem_range.mp k) u).2, if_neg (mt mem_range.mpr m)]; simp]
  refine sum_congr rfl fun u m => sum_congr rfl fun x k => ?_
  have e := eqT_add ((p.drop (9 + g)).take 2) ((p.drop (9 + g)).drop 2) (n := 2) (by simp; omega) ((brev_lt b.length s).trans_le (Nat.pow_le_pow_right two_pos hb)) u
  rw [List.take_append_drop, List.drop_drop, show 9 + g + 2 = 11 + g by omega] at e
  rw [(dm (mem_range.mp k) u).1, (dm (mem_range.mp k) u).2, if_pos (mem_range.mp m), Option.elim_some, blk_eq _ _ (by omega) ha (mem_range.mp k), add_comm (4 * u), show 4 * u = 2 ^ 2 * u by norm_num, e]
  simp only [et]; ring
theorem ns_le (l) : ns l ≤ 2 := by unfold ns; split_ifs <;> omega
def wLs (g neu : ℕ) (o τ : ℕ → K) (r b : List K) (j : ℕ) (p : List K) : K := wE g neu (r.drop (r.length - 4) ++ r.take (r.length - 4)) b j p *
  (∑ d ∈ range 128, o d ^ 2 ^ j * eqT ((ic p).drop 2) d) * ∑ i ∈ range 4, τ i ^ 2 ^ j * eqT ((ic p).take 2) i
theorem wL_ext {g ne neu nJ l} (o τ : ℕ → K) {r b : List K} (j) (hr : r.length = ne) (hb : b.length = ns l) (h : 4 ≤ ne ∧ g ≤ ne ∧ neu ≤ 2 ^ (ne - g) ∧ 11 + g ≤ nJ) :
    Ext nJ (wLs g neu o τ r b j) fun J => push (range (2 ^ ns l) ×ˢ range 128 ×ˢ range 4 ×ˢ range (2 ^ ne))
      (fun x => eqT b x.1 * (o x.2.1 * (τ x.2.2.1 * eqT r x.2.2.2))) (fun x => plL g ne neu l x.2.2.1 x.2.1 x.2.2.2 x.1) J ^ 2 ^ j := fun p e => by
  obtain ⟨k, rfl⟩ : ∃ k, ne = k + 4 := ⟨ne - 4, by omega⟩
  have lr : (r.drop k ++ r.take k).length = k + 4 := by simp [hr]; omega
  have en : ∀ F : K → ℕ → K, ∑ e ∈ range (2 ^ (k + 4)), F (eqT r e) (eN (k + 4) e) = ∑ E ∈ range (2 ^ (k + 4)), F (et (r.drop k ++ r.take k) E) E := fun F => by
    have a := sum_app (r.take k) (r.drop k) (m := k) (n := 4) (by simp [hr]) fun x e => F x (eN (k + 4) e)
    rw [List.take_append_drop] at a
    simp only [et, List.reverse_append]
    rw [a, sum_app _ _ (by simp [hr]) F]
    refine Eq.trans (sum_congr rfl fun y _ => ?_) (sum_et (r.drop k) (by simp [hr]) fun v y => ∑ x ∈ range (2 ^ k), F (et (r.take k) x * v) (x + 2 ^ k * y))
    refine Eq.trans (sum_congr rfl fun x m => ?_) (sum_et (r.take k) (by simp [hr]) fun v x => F (v * eqT (r.drop k) y) (x + 2 ^ k * brev 4 y))
    rw [eN, Nat.add_sub_cancel, (dm (mem_range.mp m) y).1, (dm (mem_range.mp m) y).2, add_comm, mul_comm (brev 4 y)]
  rw [← push_ext _ _ _ _ _ p e, wLs, hr, Nat.add_sub_cancel, mul_assoc, sum_mul_sum]
  simp only [sum_product, mul_sum]
  rw [sum_comm (s := range (2 ^ ns l))]; refine sum_congr rfl fun d m => ?_
  rw [sum_comm (s := range (2 ^ ns l))]; refine sum_congr rfl fun i n => ?_
  have := mem_range.mp m; have := mem_range.mp n
  have w := wE_eq (g := g) (neu := neu) (re := r.drop k ++ r.take k) (b := b) (p := p) j (show i + 4 * d < 512 by omega) (by omega) (lr ▸ h.2.2.1) (hb ▸ ns_le l) (by omega)
  have q := eqT_add ((ic p).take 2) ((ic p).drop 2) (n := 2) rfl (show i < 2 ^ 2 by omega) d
  rw [List.take_append_drop, show 2 ^ 2 * d = 4 * d by norm_num] at q
  rw [lr, hb, q] at w
  refine Eq.trans (Eq.trans (by ring) (congrArg ((o d * τ i) ^ 2 ^ j * ·) w.symm)) ?_
  rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
  rw [← en fun x E => (eqT b s * x) ^ 2 ^ j * (if E / 2 ^ g < neu then some (blk g (i + 4 * d) (E % 2 ^ g) (4 * (E / 2 ^ g) + brev (ns l) s)) else none).elim 0 (eqT p), mul_sum]
  exact sum_congr rfl fun _ _ => by rw [rd1_eq e, plL]; ring
def fiP (ne ni I : ℕ) : ℕ × ℕ × ℕ := let a := brev 3 (I % 8) + 8 * brev 6 (I / 2 ^ (ni - 6)); let E := brev (ni - 9) (I / 8 % 2 ^ (ni - 9))
  (a % 4, a / 4, brev (ne - 4) (E % 2 ^ (ne - 4)) + 2 ^ (ne - 4) * brev 4 (E / 2 ^ (ne - 4)))
theorem eN_inv {k y} (E : y < 2 ^ (k + 4)) : eN (k + 4) (brev k (y % 2 ^ k) + 2 ^ k * brev 4 (y / 2 ^ k)) = y := by
  rw [eN, Nat.add_sub_cancel, (dm (brev_lt _ _) _).1, (dm (brev_lt _ _) _).2, brev_brev (Nat.div_lt_of_lt_mul (by rwa [← pow_add])), brev_brev (Nat.mod_lt _ (by positivity)), Nat.div_add_mod']
def wPs (g neu nt : ℕ) (r b : List K) (j : ℕ) (p : List K) : K := ee j (r.drop (3 + nt) ++ r.take 3).reverse (ic p) * wE g neu ((r.drop 3).take nt) b j p
theorem sum_fi {nt} {r : List K} (hr : r.length = 9 + nt) (F : K → ℕ → ℕ → K) : ∑ I ∈ range (2 ^ (9 + nt)), F (eqT r I) (brev 3 (I % 8) + 8 * brev 6 (I / 2 ^ (3 + nt))) (brev nt (I / 8 % 2 ^ nt)) =
    ∑ a ∈ range (2 ^ 9), ∑ E ∈ range (2 ^ nt), F (et (r.drop (3 + nt) ++ r.take 3) a * et ((r.drop 3).take nt) E) a E := by
  have a := sum_app (r.take 3) (r.drop 3) (m := 3) (n := nt + 6) (by simp; omega) fun x I => F x (brev 3 (I % 8) + 8 * brev 6 (I / 2 ^ (3 + nt))) (brev nt (I / 8 % 2 ^ nt))
  have b := sum_app ((r.drop 3).take nt) ((r.drop 3).drop nt) (m := nt) (n := 6) (by simp; omega) fun v y => ∑ x ∈ range (2 ^ 3), F (eqT (r.take 3) x * v) (brev 3 x + 8 * brev 6 (y / 2 ^ nt)) (brev nt (y % 2 ^ nt))
  rw [List.take_append_drop] at a b
  rw [show 9 + nt = 3 + (nt + 6) by omega, a, sum_congr rfl fun y _ => sum_congr rfl fun x m => by
    rw [pow_add 2 3, ← Nat.div_div_eq_div_mul, show x + 2 ^ 3 * y = x + 8 * y by norm_num, (dm (mem_range.mp m : x < 8) y).1, show 2 ^ 3 = 8 by norm_num, (dm (mem_range.mp m : x < 8) y).2], b, List.drop_drop]
  simp only [et, List.reverse_append]
  rw [sum_app (m := 3) (n := 6) _ _ (by simp; omega) fun v a => ∑ E ∈ range (2 ^ nt), F (v * eqT ((r.drop 3).take nt).reverse E) a E]
  refine Eq.trans (sum_congr rfl fun h _ => ?_) (sum_et (r.drop (3 + nt)) (by simp; omega) fun v h => ∑ x ∈ range (2 ^ 3), ∑ E ∈ range (2 ^ nt), F (et (r.take 3) x * v * et ((r.drop 3).take nt) E) (x + 2 ^ 3 * h) E)
  refine Eq.trans (sum_comm.trans (sum_congr rfl fun x _ => ?_)) (sum_et (r.take 3) (by simp; omega) fun v x => ∑ E ∈ range (2 ^ nt), F (v * eqT (r.drop (3 + nt)) h * et ((r.drop 3).take nt) E) (x + 2 ^ 3 * brev 6 h) E)
  refine Eq.trans (sum_congr rfl fun E m => ?_) (sum_et ((r.drop 3).take nt) (by simp; omega) fun v E => F (eqT (r.take 3) x * eqT (r.drop (3 + nt)) h * v) (brev 3 x + 2 ^ 3 * brev 6 h) E)
  rw [(dm (mem_range.mp m) h).1, (dm (mem_range.mp m) h).2, mul_assoc, mul_comm (eqT (r.drop (3 + nt)) h)]; rfl
theorem wP_ext {g ne neu nt nJ l} {r b : List K} (j) (hr : r.length = 9 + nt) (hb : b.length = ns l) (h : 4 ≤ ne ∧ nt ≤ ne ∧ g ≤ nt ∧ neu ≤ 2 ^ (nt - g) ∧ 11 + g ≤ nJ) :
    Ext nJ (wPs g neu nt r b j) fun J => push (range (2 ^ ns l) ×ˢ range (2 ^ (9 + nt))) (fun x => eqT b x.1 * eqT r x.2)
      (fun x => plL g ne neu l (fiP ne (9 + nt) x.2).1 (fiP ne (9 + nt) x.2).2.1 (fiP ne (9 + nt) x.2).2.2 x.1) J ^ 2 ^ j := fun p e => by
  obtain ⟨k, rfl⟩ : ∃ k, ne = k + 4 := ⟨ne - 4, by omega⟩
  have lr : ((r.drop 3).take nt).length = nt := by simp; omega
  rw [← push_ext _ _ _ _ _ p e, wPs, ← ee_sum j (n := 9) (by simp; omega) rfl]
  simp only [sum_product, plL, fiP, Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.mod_add_div, rd1_eq e, show 9 + nt - 6 = 3 + nt by omega,
    eN_inv ((brev_lt nt _).trans_le (Nat.pow_le_pow_right two_pos h.2.1))]
  rw [sum_congr rfl fun s _ => sum_fi hr fun v a E => (eqT b s * v) ^ 2 ^ j * (if E / 2 ^ g < neu then some (blk g a (E % 2 ^ g) (4 * (E / 2 ^ g) + brev (ns l) s)) else none).elim 0 (eqT p), sum_comm, sum_mul]
  refine sum_congr rfl fun a m => ?_
  have w := wE_eq (g := g) (neu := neu) (re := (r.drop 3).take nt) (b := b) (p := p) j (mem_range.mp m) (by omega) (lr.symm ▸ h.2.2.2.1) (hb ▸ ns_le l) (by omega)
  rw [lr, hb] at w
  rw [mul_assoc, ← w]; simp only [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem sum_eq1 (r : List K) : ∑ i ∈ range (2 ^ r.length), eqT r i = 1 := by simpa [mle_eq, ip] using mle_one r
theorem et_blk {r : List K} {s} (h : s ≤ r.length) (x y) (l : x < 2 ^ s) : et r (x + 2 ^ s * y) = et (r.drop (r.length - s)) x * et (r.take (r.length - s)) y := by
  have := eqT_add (r.drop (r.length - s)).reverse (r.take (r.length - s)).reverse (by simp; omega) l y
  rwa [← List.reverse_append, List.take_append_drop] at this
theorem et_sum {r : List K} {s} (h : s ≤ r.length) (m) (f : ℕ → K) : ∑ p ∈ range (2 ^ s * m), et r p * f (p / 2 ^ s) = ∑ y ∈ range m, et (r.take (r.length - s)) y * f y := by
  have := sum_eq1 (r.drop (r.length - s)).reverse
  rw [show (r.drop (r.length - s)).reverse.length = s by simp; omega] at this
  rw [sum_split]; refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl fun x l => by rw [et_blk h _ _ (mem_range.mp l), (dm (mem_range.mp l) y).2, mul_assoc], ← sum_mul]; unfold et; rw [this, one_mul]
def pre (a b : List K) (m : ℕ) : K := ∑ y ∈ range m, et a y * et b y
/-- a factor on an aligned run of 2^k slots: kappa's term -/
theorem run_ext {n k off} {c : List K} (hk : k ≤ c.length) (hn : k ≤ n) (d : 2 ^ k ∣ off) (b : off + 2 ^ k ≤ 2 ^ n) {sl : ℕ → Option ℕ}
    (h : ∀ t < 2 ^ c.length, sl t = if brev c.length t < 2 ^ k then some (brev n (off + brev c.length t)) else none) :
    Ext n (fun r => et (c.take (c.length - k)) 0 * ee 0 (c.drop (c.length - k)).reverse (r.drop (n - k)).reverse * et (r.take (n - k)) (off / 2 ^ k)) (push (range (2 ^ c.length)) (eqT c) sl) := fun r e => by
  obtain ⟨y, rfl⟩ := d
  have := push_ext (range (2 ^ c.length)) (eqT c) sl n 0 r e
  simp only [pow_zero, pow_one] at this
  dsimp only
  rw [← this, ← ee_sum 0 (n := k) (by simp; omega) (by simp; omega), sum_congr (rfl : range (2 ^ c.length) = _) fun t m => by rw [h t (mem_range.mp m), rd1_eq e],
    sum_et c rfl fun v t => v * (if t < 2 ^ k then some (brev n (2 ^ k * y + t)) else none).elim 0 (eqT r), Nat.mul_div_cancel_left _ (by positivity),
    ← sum_subset (range_mono (Nat.pow_le_pow_right two_pos hk)) fun t _ m => by rw [if_neg (mt mem_range.mpr m)]; simp, mul_sum, sum_mul]
  refine sum_congr rfl fun t m => ?_
  have m := mem_range.mp m
  have a := et_blk hk t 0 m; have z := et_blk (e ▸ hn) t y m
  have q := eqT_rev r.reverse (2 ^ k * y + t) (by simp [e]; omega)
  rw [List.reverse_reverse, List.length_reverse, e] at q
  rw [mul_zero, add_zero] at a; rw [e, add_comm] at z
  rw [if_pos m, Option.elim_some, q, a]; exact Eq.trans (by simp only [et]; ring) (congrArg _ z.symm)
namespace KL
variable {L : KL} {P : SlotProgramsModel.Prog} {A : Clms Q} {TB : T2 Q}
def omS (L : KL) (P : SlotProgramsModel.Prog) (ν r : List Q) : Q := ∑ s ∈ range 13, (pre (r.take (L.n - s)) (ν.take (L.n - s)) (up P s / 2 ^ s) - pre (r.take (L.n - s)) (ν.take (L.n - s)) (P.cls.getD s 0 / 2 ^ s))
theorem om_ext (h : L.OK P A TB) (n : 12 ≤ L.n) (u : ∀ s < 13, 2 ^ s ∣ up P s) {ν : List Q} (l : ν.length = L.n) : Ext L.n (omS L P ν) ((L.slot P).om ν) := fun r e => by
  let f := fun p => ∑ q ∈ range (2 ^ L.n), if row (P.cls.getD · 0) p 12 = row (P.cls.getD · 0) q 12 then et ν q else 0
  have un : ∀ s < 13, up P s ≤ P.ns := fun s => by
    induction s with
    | zero => exact fun _ => le_rfl
    | succ s ih => exact fun l => (h.cls.2.2 s (by omega)).1.trans (ih (by omega))
  have a : mle r ((L.slot P).om ν) = ∑ p ∈ range P.ns, et r p * f p := by
    rw [sum_congr rfl fun p m => (by rw [if_pos (mem_range.mp m)] : et r p * f p = et r p * if p < P.ns then f p else 0), sum_subset (range_mono h.cls.1) fun p _ m => by
      rw [if_neg (mt mem_range.mpr m), mul_zero], ← sum_et r e fun v p => v * if p < P.ns then f p else 0, mle_eq, ip, e]
    refine sum_congr rfl fun p _ => congrArg _ ?_
    simp only [Slot.om, slot, decide_eq_true_eq, f]
    split_ifs with y
    · simp only [y, true_and]; convert sum_et ν l fun v q => if row (P.cls.getD · 0) (brev L.n p) 12 = row (P.cls.getD · 0) q 12 then v else 0
    · simp only [y, false_and, if_false, sum_const_zero]
  have cl : ∀ {s p}, s < 13 → P.cls.getD s 0 ≤ p → p < up P s → ∀ q, q / 2 ^ s = p / 2 ^ s → P.cls.getD s 0 ≤ q ∧ q < up P s := fun {s p} k a b q e => by
    obtain ⟨x, ex⟩ := (h.cls.2.2 s k).2; obtain ⟨y, ey⟩ := u s k
    rw [ex, mul_comm, ← Nat.le_div_iff_mul_le (by positivity)] at a ⊢; rw [ey, mul_comm, ← Nat.div_lt_iff_lt_mul (by positivity)] at b ⊢; omega
  have b : ∀ s < 13, ∀ p, P.cls.getD s 0 ≤ p → p < up P s → f p = et (ν.take (L.n - s)) (p / 2 ^ s) := fun s k p a b => by
    have pw : 2 ^ L.n = 2 ^ s * 2 ^ (L.n - s) := by rw [← pow_add]; congr; omega
    have := et_sum (r := ν) (s := s) (by omega) (2 ^ (L.n - s)) fun y => if y = p / 2 ^ s then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range, l, ← pw] at this
    rw [if_pos (Nat.div_lt_of_lt_mul (pw ▸ b.trans_le ((un s k).trans h.cls.1)))] at this
    refine Eq.trans (sum_congr rfl fun q _ => if_congr ?_ rfl rfl) this
    have p0 := cl k a b (p / 2 ^ s * 2 ^ s) (Nat.mul_div_cancel _ (by positivity))
    rw [(row_eq h a b 12 le_rfl (by omega)).2]
    refine ⟨fun e => ?_, fun e => by rw [(row_eq h (cl k a b q e).1 (cl k a b q e).2 12 le_rfl (by omega)).2, e]⟩
    by_cases c : q < P.ns
    · obtain ⟨t, k', b1, b2⟩ := cls_ex h c
      rw [(row_eq h b1 b2 12 le_rfl (by omega)).2] at e
      have q0 := cl k' b1 b2 (q / 2 ^ t * 2 ^ t) (Nat.mul_div_cancel _ (by positivity))
      obtain rfl : t = s := by
        by_contra n
        rcases lt_or_gt_of_ne n with n | n
        · have := (row_eq h b1 b2 (s - 1) (by omega) (by omega)).1; rw [up, if_neg (by omega)] at p0; omega
        · have := (row_eq h a b (t - 1) (by omega) (by omega)).1; rw [up, if_neg (by omega)] at q0; omega
      exact (Nat.eq_of_mul_eq_mul_right (by positivity) e).symm
    · have : ∀ m ≤ 12, row (P.cls.getD · 0) q m = q := fun m => by
        induction m with
        | zero => exact fun _ => rfl
        | succ m ih => exact fun l => by rw [row, if_neg (by have := un (m + 1) (by omega); rw [up, if_neg (by omega)] at this; simp only [Nat.add_sub_cancel] at this; omega), ih (by omega)]
      rw [this 12 le_rfl] at e; have := un s k; omega
  have t := sum_range_sub' (fun s => ∑ p ∈ range (up P s), et r p * f p) 13
  rw [show up P 13 = 0 from h.cls.2.1, sum_range_zero, sub_zero] at t
  refine Eq.trans (sum_congr rfl fun s m => ?_) (t.trans a.symm)
  have k := mem_range.mp m
  have z := fun m => et_sum (r := r) (s := s) (by omega) m (et (ν.take (L.n - s)))
  simp only [pre, ← e ▸ z, Nat.mul_div_cancel' (u s k), Nat.mul_div_cancel' (h.cls.2.2 s k).2]
  rw [← sum_Ico_eq_sub _ (h.cls.2.2 s k).1, show up P (s + 1) = P.cls.getD s 0 from rfl, ← sum_Ico_eq_sub _ (h.cls.2.2 s k).1]
  exact sum_congr rfl fun p m => by rw [b s k p (mem_Ico.mp m).1 (mem_Ico.mp m).2]
def pbS (L : KL) (pub : ℕ → ℕ → Q) (np : ℕ) (c rp r : List Q) : Q := et (c.take 9) 0 * et (c.drop 9) (2 * (L.nu - 1)) * ∑ k ∈ range np, et r k * if k = 0 then 1 else ∑ a ∈ range (2 ^ L.g), et rp a * pub a k
theorem pb_ext (h : L.nu - 1 < 2 ^ L.ub) {pub np} (z : 0 < np ∧ np ≤ 2 ^ 11 ∧ ∀ a k, np ≤ k → pub a k = 0) {c rp : List Q} (l : c.length = 10 + L.ub) (m : rp.length = L.g) :
    Ext 11 (pbS L pub np c rp) fun u => mle c fun b => mle rp fun j => L.x pub j b u := fun r e => by
  rw [pbS, mul_sum, sum_subset (range_mono z.2.1) fun k _ n => by have := mt mem_range.mpr n; simp [z.2.2 _ k (by omega), show k ≠ 0 by omega],
    ← sum_et r e fun v k => _ * (v * if k = 0 then 1 else ∑ a ∈ range (2 ^ L.g), et rp a * pub a k), mle_eq, ip, e]
  refine sum_congr rfl fun u _ => (mul_left_comm _ _ _).trans (congrArg _ ?_)
  have d := L.cidx_dec ((L.nu - 1) * 512) 0
  rw [show in9 _ = 0 by unfold in9; omega, Nat.mul_div_cancel _ (by norm_num), brev_zero] at d
  rw [mle_eq, ip, l, sum_eq_single (L.cidx ((L.nu - 1) * 512) 0) (fun b _ n => ?_) fun n => absurd (mem_range.mpr (d.2.2.2 two_pos)) n]
  · congr 1
    · have a := eqT_app (c.take 9) (c.drop 9) (L.cidx ((L.nu - 1) * 512) 0)
      have lt : L.cidx ((L.nu - 1) * 512) 0 / 2 ^ 9 < 2 ^ (L.ub + 1) := Nat.div_lt_of_lt_mul (by have := d.2.2.2 two_pos; rwa [← pow_add, show 9 + (L.ub + 1) = 10 + L.ub by omega])
      have l9 : (c.take 9).length = 9 := by simp; omega
      have lu : (c.drop 9).length = L.ub + 1 := by simp; omega
      rw [List.take_append_drop, ← eqT_rev (c.take 9) _ (Nat.mod_lt _ (by positivity)), ← eqT_rev (c.drop 9) _ (by rw [l9, lu]; exact lt), l9, lu, brev_top _ _ lt,
        Nat.div_div_eq_div_mul, ← pow_add, d.2.2.1, show 2 ^ 9 = 512 by norm_num, d.1, d.2.1, brev_brev h, brev_zero] at a
      exact a.symm
    · simp only [x, d, brev_brev h, and_self, if_true]; split_ifs
      exacts [(mle_one _).symm, by rw [mle_eq, ip, m, sum_et rp m fun v a => v * pub a _]]
  · rw [mle_congr (g := fun _ => 0 * 1) fun j _ => by
      rw [zero_mul]; refine if_neg fun y => n ?_
      have := Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul ((show 2 ^ (9 + L.ub) = 512 * 2 ^ L.ub by ring) ▸ (Nat.div_eq_zero_iff_lt (by positivity)).mp y.2.2))
      rw [cidx, show in9 _ = 0 by unfold in9; omega, Nat.mul_div_cancel _ (by norm_num), ← y.1, brev_brev (Nat.mod_lt _ (by positivity)), this, brev_zero]; omega, mle_cmul, zero_mul, mul_zero]
end KL
end TowerProofs
