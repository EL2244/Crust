import Validator.ValidatorProofs.FieldLayout
import Validator.ValidatorProofs.BaseLinearMaps
import Validator.ValidatorParts.Words
/-! Coins as read, words of kind 5, and the column test on words. -/
open Finset Polynomial
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
theorem kws_get (s) {n j} (h : j < n) : (kws s n)[j]! = ckw s j := by
  rw [kws, words_eq, get_map _ (by simpa), tab_get _ h, app_PHI]; rfl
theorem word_drop (s : Str) (a j) : F.word (s.drop (16 * a)) j = F.word s (a + j) := by
  rw [word_eq, word_eq, List.drop_drop, Nat.mul_add]
theorem ckw_dr (s : Str) (a j) : ckw (s.drop (16 * a)) j = ckw s (a + j) := congrArg phi (word_drop s a j)
theorem sl_drop (s : Str) (a o n) : sl (s.drop a) o n = sl s (a + o) n := by rw [sl, sl, List.drop_drop]
theorem symsGo_get : ∀ n s (o : V) j, j < o.size + n → (symsGo n s o)[j]! = if j < o.size then o[j]! else sym s (2 * (j - o.size))
  | 0, _, _, _, h => (if_pos h).symm
  | n + 1, s, o, j, h => by
    rw [symsGo, symsGo_get n _ _ j (by rw [Array.size_push]; omega), Array.size_push, Array.push_eq_append, get_append]
    split_ifs with a b
    · rfl
    · rw [show j - o.size = 0 by omega]; rfl
    · omega
    · rw [sym, sym, sl_drop]; congr 3; omega
theorem syms_get (s a) {n j} (h : j < n) : (symsGo n (s.drop a) #[])[j]! = sym s (a + 2 * j) := by
  rw [symsGo_get _ _ _ _ (by simpa), if_neg (by simp), sym, sl_drop]; rfl
namespace Tables
variable (T : Tables) (co : Str)
theorem cn_M {j} (h : j < 640) : (T.cn co).M[j]! = ckw co j := kws_get _ h
theorem cn_a {j} (h : j < 640) : (T.cn co).a[j]! = ckw co (640 + j) := (kws_get _ h).trans (ckw_dr co 640 j)
theorem cn_c (j : Fin T.nv) : (T.cn co).c[j.1]! = T.cL co j := (kws_get _ j.2).trans (ckw_dr co 1280 j)
theorem cn_r (j) (h : j < 5) : (kws (co.drop (20480 + 16 * T.nv)) 5)[j]! = ckw co (1280 + j + T.nv) := by
  rw [kws_get _ h, show 20480 + 16 * T.nv = 16 * (1280 + T.nv) by omega, ckw_dr, Nat.add_right_comm]
theorem cn_R : ((T.cn co).r0, (T.cn co).r1, (T.cn co).r2) = T.cR co :=
  Prod.ext (T.cn_r co 0 (by decide)) (Prod.ext (T.cn_r co 1 (by decide)) (T.cn_r co 2 (by decide)))
theorem cn_xi : (T.cn co).xi = T.cXi co := T.cn_r co 3 (by decide)
theorem cn_th : (T.cn co).th = T.cTh co := T.cn_r co 4 (by decide)
theorem cn_S {j} (h : j < 640) : (T.cn co).S[j]! = ckw (co.drop (20560 + 16 * T.nv + 2 * T.nO)) j :=
  (kws_get _ h).trans (by rw [List.drop_drop]; congr 2; omega)
theorem cn_aa {j} (h : j < T.nO) : (T.cn co).aa[j]! = sym co (20560 + 16 * T.nv + 2 * j) :=
  (tab_get _ h).trans (by rw [sym, sym, sl_drop]; congr 3; omega)
end Tables
attribute [local irreducible] tab Xt Tables.colW Tables.cn Tables.aw Tables.awAt rawAt Tables.PC lagDen
/-- The word k of kind 5 for row q. -/
noncomputable def GW.p (G : GW) (q k : ℕ) : F :=
  if k < 7008 then aeval G.y[q]! (Xp k) else if k < 7648 then G.mb[q]! * aeval G.y[q]! (Xp (k - 7008)) else 0
theorem GW.w5_size (G : GW) (nu) : (G.w5 nu).size = 7648 := tab_size _ _
theorem GW.w5_get (G : GW) (nu : V) (k : ℕ) : (G.w5 nu)[k]! = ∑ q ∈ range 40, nu[q]! * G.p q k := by
  rw [GW.w5, tab_get', sum_eq, sum_eq]
  unfold GW.p
  split_ifs with a b
  · exact sum_congr rfl fun q m => by rw [tab_get _ (mem_range.1 m), Xt_get _ _ (by omega)]
  · exact sum_congr rfl fun q m => by rw [tab_get _ (mem_range.1 m), Xt_get _ _ (by omega), mul_assoc]
  · omega
  · simp
namespace Tables
variable {T : Tables} (k : T.Ok) {i : Item}
theorem gw_size (P) : (T.gw P i).w.size = T.PC + 40 * (64 * T.NB) := tab_size _ _
theorem gw_low (P) {j} (h : j < T.PC) : (T.gw P i).w[j]! =
    if j < 1447 ∧ j ≠ 33 then rawAt i.st (i.pl T) j else T.awAt (T.aw P (T.cn (i.co.take T.n6)) i.st) j :=
  (tab_get _ (by omega)).trans (if_pos h)
include k in
/-- The row of an opened column is the test keep. -/
theorem keep_of (o : T.okW i) {q} (h : q < 40) {m1 m6 u}
    (c : ColOk T (fun j => (T.gw T.pre i).w[T.PC + 64 * T.NB * q + j]!) ((T.gw T.pre i).p q) m1 m6 u) :
    T.keep (i.co.take T.n6) m1 m6 (i.pl T)[q]! u := by
  simp only [okW, Bool.and_eq_true] at o
  have b := of_all o.2 h
  simp only [Bool.and_eq_true] at b
  simp only [keep, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨o.1, b.2⟩, Eq.trans (congrArg (fun x => (phiInv x).toNat % 2 ^ 16) ?_) c⟩
  have n : 8 + T.ns ≤ 64 * T.NB := by have := k.n; unfold ns; omega
  have y : (T.gw T.pre i).y[q]! = wt (i.pl T)[q]! := tab_get _ h
  have w : (T.cws T.pre i.co)[q]! = _ := tab_get _ h
  have mb : (T.gw T.pre i).mb[q]! = (T.cws T.pre i.co)[q]!.mb := tab_get _ h
  rw [dotAt_eq, dot_eq, dot_eq, mul_sum]
  refine congrArg₂ _ (sum_congr rfl fun j m => ?_) (congrArg₂ _ (sum_congr rfl fun j m => ?_) (sum_congr rfl fun j m => ?_)) <;> rw [mem_range] at m
  · have l : 64 * T.NB * q + (8 + j) < 40 * (64 * T.NB) := by nlinarith
    rw [zero_add, syms_get _ _ m]
    refine congrArg _ (Eq.symm ((tab_get _ (by omega)).trans ?_))
    rw [if_neg (by omega), Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.add_zero, w]; rfl
  · rw [syms_get _ _ m, GW.p, if_pos m, y, Xt_get _ _ (by omega), one_mul]
  · rw [kws_get _ m, ckw_dr m1 2, GW.p, if_neg (by omega), if_pos (by omega), y, Xt_get _ _ (by omega), one_mul, mb, w, Nat.add_sub_cancel_left,
      mul_left_comm]; rfl
end Tables
end ByteValidator
