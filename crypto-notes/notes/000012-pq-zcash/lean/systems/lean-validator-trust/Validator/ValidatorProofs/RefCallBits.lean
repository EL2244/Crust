import Validator.ValidatorProofs.RefGates
/-! Views on the bits of calls; the strings that chained calls spell. -/
open Finset
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
set_option maxRecDepth 4000
namespace ByteValidator.ReferenceRows
theorem bit_sl (s : Str) (o n t : ℕ) : (val (sl s o n)).testBit t = (decide (t < 8 * n) && (val s).testBit (8 * o + t)) := by
  rw [sl, val_take, val_drop, show 256 = 2 ^ 8 from rfl, ← pow_mul, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm]
theorem str_ext {s t : Str} {n} (a : s.length = n) (b : t.length = n) (h : ∀ i < 8 * n, (val s).testBit i = (val t).testBit i) : s = t := by
  have k : ∀ {s : Str} {i}, s.length = n → 8 * n ≤ i → (val s).testBit i = false := fun e l => Nat.testBit_lt_two_pow
    ((val_lt _).trans_le (by rw [e, show 256 = 2 ^ 8 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right two_pos l))
  exact val_inj (a.trans b.symm) (Nat.eq_of_testBit_eq fun i => (lt_or_ge i _).elim (h i) fun l => by rw [k a l, k b l])
theorem lin_sum (im : V) (y : F) : linMap im y = ∑ i ∈ range 128, if y.bit i then im[i]! else 0 := sum_eq _ _
theorem msk_bit (p) (y : F) {i} (h : i < 128) : (linMap (msk p) y).bit i = (p i && y.bit i) := by
  refine b2_inj ((bitsL_apply _ ⟨i, h⟩).symm.trans ?_)
  rw [lin_sum, map_sum, Finset.sum_apply, sum_eq_single_of_mem i (mem_range.2 h) fun j l n => ?_] <;> rw [bitsL_apply, msk]
  · rw [tab_get _ h]; cases p i <;> cases y.bit i <;> simp [F.bit_xb _ h]
  · rw [tab_get _ (mem_range.1 l)]; cases p j <;> cases y.bit j <;> simp [F.bit_xb _ (mem_range.1 l), n, b2]
theorem lin_XB (y : F) : linMap XB y = y := F.ext_bit fun _ h => msk_bit (fun _ => true) y h
theorem lin_bitm (y : F) {b} (h : b < 128) : linMap (bitm b) y = .ofBool (y.bit b) := by
  rw [lin_sum, sum_eq_single_of_mem b (mem_range.2 h) fun j l n => by rw [bitm, tab_get _ (mem_range.1 l), if_neg n, ite_self], bitm, tab_get _ h, if_pos rfl]
  rfl
theorem lin_sym (s : Str) (j : ℕ) : linMap SYM[j % 4]! ⟨lane s (4 + j / 4), 0⟩ = sym s (32 + 2 * j) := by
  rw [lin_sum, SYM, tab_get _ (by omega), sym, sy, span, sum_eq]
  refine (sum_of_injOn (16 * (j % 4) + ·) (fun _ _ _ _ => Nat.add_left_cancel) (fun t l => ?_) (fun i l n => ?_) fun t l => ?_).symm <;> replace l := mem_range.1 l
  · exact mem_range.2 (show 16 * (j % 4) + t < _ by omega)
  · rw [tab_get _ l, if_neg fun e : i / 16 = j % 4 => n ⟨i % 16, mem_range.2 (show i % 16 < 16 by omega), show 16 * (j % 4) + i % 16 = i by omega⟩, ite_self]
  · rw [tab_get _ (by omega), if_pos (show (16 * (j % 4) + t) / 16 = _ by omega), show (16 * (j % 4) + t) % 16 = t by omega, bit_sl, F.bit,
      if_pos (show 16 * (j % 4) + t < 64 by omega), ubit_lane _ _ (by omega), decide_eq_true l, Bool.true_and, show 64 * (4 + j / 4) + (16 * (j % 4) + t) = 8 * (32 + 2 * j) + t by omega]
theorem ofBool_xor (a b : Bool) : F.ofBool (a ^^ b) = .ofBool a + .ofBool b := by rw [ofBool_eq, b2_xor, map_add, ← ofBool_eq, ← ofBool_eq]
theorem mul_ofBool (c : F) (b : Bool) : c * .ofBool b = if b then c else 0 := by cases b; exacts [mul_zero c, mul_one c]
variable (a : ℕ → St)
/-- The sum of lanes. -/
def X (L : List ℕ) : UInt64 := L.foldr (lnOf a · ^^^ ·) 0
theorem X_nil : X a [] = 0 := rfl
theorem X_cons (l L) : X a (l :: L) = lnOf a l ^^^ X a L := rfl
theorem X_app (L M) : X a (L ++ M) = X a L ^^^ X a M := by
  induction L with
  | nil => exact UInt64.zero_xor.symm
  | cons l L i => rw [List.cons_append, X_cons, i, X_cons, UInt64.xor_assoc]
theorem X_perm {L M} (h : L.Perm M) : X a L = X a M :=
  h.foldr_eq' (fun _ _ _ _ _ => by rw [← UInt64.xor_assoc, ← UInt64.xor_assoc, UInt64.xor_comm (lnOf a _)]) _
theorem ln_il (s) {l} (h : l < 25) : lnOf a (il s l) = (a s)[l]! := by
  rw [lnOf, il, if_neg (by omega), show (50 * s + 2 * l) / 50 = s by omega, show (50 * s + 2 * l) / 2 % 25 = l by omega]
theorem ln_ol (s) {l} (h : l < 25) : lnOf a (ol s l) = (perm (a s))[l]! := by
  rw [lnOf, ol, if_pos (by omega), show (50 * s + 2 * l + 1) / 50 = s by omega, show (50 * s + 2 * l + 1) / 2 % 25 = l by omega]
theorem lsum_X (L z) : lsum L (xOf a · z) = .ofBool (ubit (X a L) z) := by
  rw [lsum_eq]
  induction L with
  | nil => rw [X_nil, ubit_zero]; rfl
  | cons l L i => rw [List.map_cons, List.sum_cons, i, X_cons, ubit_xor, ofBool_xor]; rfl
theorem view_eq (im lo hi) : viewP im (xOf a) lo hi = linMap im ⟨X a lo, X a hi⟩ := by
  rw [lin_sum, sum_range_add _ 64 64, viewP, sum_eq, sum_eq]
  refine congrArg₂ _ (sum_congr rfl fun z l => ?_) (sum_congr rfl fun z _ => ?_) <;> rw [lsum_X, mul_ofBool, F.bit]
  · rw [if_pos (mem_range.1 l)]
  · rw [if_neg (show ¬ 64 + z < 64 by omega), Nat.add_sub_cancel_left]
theorem lsum_lbit (x : ℕ → ℕ → F) (L z) : lsum L (lbit x · z) = lsum (L.filter (· ≠ NOL)) (x · z) := by
  simp only [lsum_eq]
  induction L with
  | nil => rfl
  | cons l L i => by_cases h : l = NOL <;> simp [List.filter_cons, lbit, h] at i ⊢ <;> exact i
theorem half_eq (P : PFile) (h : ℕ) (e : P.fxv (xOf a) (h / 2) = 0) : X a (P.half h).1 = (P.half h).2 := by
  simp only [PFile.fxv, viewOf, lsum_lbit] at e
  have := ((lin_XB _).symm.trans (view_eq a XB _ _).symm).trans (CharTwo.add_eq_zero.1 e)
  unfold PFile.half; split; exacts [congrArg F.lo this, congrArg F.hi this]
def Lks (L : List Lk) : Prop := ∀ t ∈ L, X a t.1 >>> t.2.1 = t.2.2
theorem linked_ok (P : PFile) {L} (h : P.linked L = true) (e : ∀ j < P.fx.size, P.fxv (xOf a) j = 0) : Lks a L := fun t m => by
  have := List.all_eq_true.1 h t m
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isPerm_iff] at this
  rw [← X_perm a this.1.2, half_eq a P _ (e _ this.1.1), this.2]
theorem mem_rng {α} {n} {f : ℕ → List α} {p : α → Prop} : (∀ t ∈ rng n f, p t) ↔ ∀ i < n, ∀ t ∈ f i, p t := by
  simp only [rng, List.forall_mem_flatMap, List.mem_range]
/-- The string whose blocks are those of calls s .. s + n. -/
def str (s n : ℕ) : Str := (lanes (17 * (n + 1)) fun j => X a (bl s j)).take (136 * n + 135)
theorem str_len (s n) : (str a s n).length = 136 * n + 135 := by rw [str, List.length_take, lanes_len]; omega
theorem lane_str (s) {n j} (h : j < 17 * n + 16) : lane (str a s n) j = X a (bl s j) := by rw [str, lane_take _ (by omega), lane_lanes _ (by omega)]
theorem X_io (s b) {l} (h : l < 25) : (a (s + b))[l]! = (if b = 0 then (0 : UInt64) else (perm (a (s + (b - 1))))[l]!) ^^^ X a (io s b l) := by
  rw [io, X_cons, ln_il _ _ h]; split
  · rw [X_nil, UInt64.xor_zero, UInt64.zero_xor]
  · rw [X_cons, X_nil, UInt64.xor_zero, ln_ol _ _ h, show s + b - 1 = s + (b - 1) by omega, UInt64.xor_comm (a _)[l]!, ← UInt64.xor_assoc,
      UInt64.xor_self, UInt64.zero_xor]
theorem lane_one (s) {j} (h : j < 16) : lane (str a s 0) j = (a s)[j]! := by
  rw [lane_str _ _ h, bl, show j / 17 = 0 by omega, show j % 17 = j by omega, io, if_pos rfl, X_cons, X_nil, UInt64.xor_zero, ln_il _ _ (by omega)]; rfl
variable {a}
theorem sponge_str {s n} (h : Lks a (seg s n)) : sponge (str a s n) = ((List.range (n + 1)).map fun k => a (s + k), perm (a (s + n))) := by
  simp only [Lks, seg, caps, List.forall_mem_cons, mem_rng, List.not_mem_nil, false_imp_iff, implies_true, and_true, UInt64.shiftRight_zero] at h
  have b : ∀ k, ∀ i < 17, bl s (17 * k + i) = io s k i := fun k i l => by rw [bl, show (17 * k + i) / 17 = k by omega, show (17 * k + i) % 17 = i by omega]
  have p : pad (str a s n) = lanes (17 * (n + 1)) fun j => X a (bl s j) := by
    have t := lane_lanes (n := 17 * (n + 1)) (i := 17 * n + 16) (fun j => X a (bl s j)) (by omega)
    have l := lanes_len (17 * (n + 1)) fun j => X a (bl s j)
    rw [pad_eq_fast, Fast.pad, if_pos (by rw [str_len]; omega), str]
    generalize lanes _ _ = L at t l ⊢
    refine Eq.trans (congrArg _ (val_inj (by rw [List.length_drop, l]; simp; omega) ?_)) (List.take_append_drop _ L)
    have u := congrArg UInt64.toNat h.1
    rw [← b n 16 (by omega), ← t, UInt64.toNat_shiftRight, lane_toNat, List.take_of_length_le (by rw [List.length_drop]; omega)] at u
    rw [show 136 * n + 135 = 8 * (17 * n + 16) + 7 by omega, ← List.drop_drop, val_drop]
    exact u.symm.trans (Nat.shiftRight_eq_div_pow _ _)
  refine sponge_of _ _ (by rw [str_len]; omega) fun k l i m => (X_io a s k m).trans (congrArg _ ?_)
  split
  · rw [p, lane_lanes _ (by omega), b _ _ ‹_›]
  · rw [show i = 17 + (i - 17) by omega, h.2 k (by omega) _ (by omega)]
theorem top_of {x : UInt64} {i} (l : i < 7) (h : linMap (msk fun b => 32 ≤ b && b < 64) ⟨x, 0⟩ = .ofNat ((0x9ff80703 + 4 * (i + 1)) * 2 ^ 32)) :
    x >>> 56 = 0x9F := ubit_ext fun z m => by
  have e : ubit (x >>> 56) z = ubit x (56 + z) := by rw [ubit, UInt64.toNat_shiftRight, Nat.testBit_shiftRight]; rfl
  have k : ∀ i < 7, ∀ z < 64, ubit 0x9F z = (decide (z < 8) && ((0x9ff80703 + 4 * (i + 1)) * 2 ^ 32).testBit (56 + z)) := by decide +kernel
  rw [e, k i l z m]
  by_cases t : z < 8
  · have := congrArg (·.bit (56 + z)) h
    simp only [msk_bit _ _ (show 56 + z < 128 by omega), F.bit_ofNat] at this
    simpa [F.bit, show 56 + z < 64 by omega, show 32 ≤ 56 + z by omega, show 56 + z < 128 by omega, t] using this
  · rw [ubit_ge _ (by omega), decide_eq_false t, Bool.false_and]
theorem digest_of {h d : Str} (lh : h.length = 64) (ld : d.length = 60) (e : ∀ k < 4, linMap (msk (· < 480 - 128 * k)) (F.word h k) = F.word d k) : d <+: h := by
  refine (str_ext (t := sl h 0 60) ld (by simp [sl, lh]) fun i l => ?_) ▸ List.take_prefix _ _
  have := congrArg (·.bit (i % 128)) (e (i / 128) (by omega))
  simp only [msk_bit _ _ (show i % 128 < 128 by omega), bit_word _ _ (show i % 128 < 128 by omega), Nat.div_add_mod,
    show i % 128 < 480 - 128 * (i / 128) by omega] at this
  rw [bit_sl, ← this, decide_eq_true l, Nat.zero_add]; rfl
theorem name_of {h n : Str} (ln : n.length = 32) (e0 : linMap (msk (· ≠ 0)) (F.word h 0) + linMap (bitm 1) (F.word h 0) + 1 = F.word n 0)
    (e1 : F.word h 1 = F.word n 1) : n = nmf h := by
  refine str_ext ln (le_len _ _) fun i l => ?_
  have t : ∀ j < 256, (val (h.take 32)).testBit j = (val h).testBit j := fun j m => (bit_sl h 0 32 j).trans (by rw [decide_eq_true m, Nat.zero_add]; rfl)
  have o : ∀ b j, (F.ofBool b).bit j = (b && decide (0 = j)) := fun b j => by cases b; exacts [F.bit_zero _, F.bit_xb j (by decide : 0 < 128)]
  have f : ∀ j < 128, (val n).testBit j = ((decide (j ≠ 0) && (val h).testBit j ^^ ((val h).testBit 1 && decide (0 = j))) ^^ decide (0 = j)) := fun j m => by
    have := congrArg (·.bit j) e0
    simp only [F.bit_add, msk_bit _ _ m, lin_bitm _ (by decide : 1 < 128), o, bit_word _ _ m, bit_word _ _ (by decide : 1 < 128), show (1 : F).bit j = _ from o true j] at this
    simpa using this.symm
  rw [nmf, val_le, show 256 ^ 32 = 2 ^ 256 from rfl, Nat.testBit_mod_two_pow, decide_eq_true l, Bool.true_and]
  rcases i with _ | i
  · rw [f 0 (by decide), ← t 1 (by decide), Nat.testBit_succ, Nat.testBit_zero (_ / 2), Nat.testBit_zero (_ - _)]
    generalize val (h.take 32) / 2 = k
    rcases Nat.mod_two_eq_zero_or_one k with x | x <;> simp [x]
  · rw [Nat.testBit_succ (_ - _), show ∀ k, (2 * k + 1 - k % 2) / 2 = k by omega, ← Nat.testBit_succ, t _ l]
    by_cases m : i + 1 < 128
    · simp [f _ m]
    · have := congrArg (·.bit (i + 1 - 128)) e1
      simpa only [bit_word _ _ (show i + 1 - 128 < 128 by omega), show 128 * 1 + (i + 1 - 128) = i + 1 by omega] using this.symm
theorem sym_rc (e x : ℕ → F) {u v : ℕ → F} (h : ∀ n < 192, u n = v n) (y k) : Sym kp e x u y k = Sym kp e x v y k := by
  have a : ∀ j < 3, addRc u j = addRc v j := fun j l => funext₂ fun S n => by rw [addRc, addRc, h _ (by omega)]
  have b : ∀ n q, view kp x u n q = view kp x v n q := fun n q => by
    match q with
    | 1 | 4 => simp only [view, fwd, a 0 (by decide), a 1 (by decide), a 2 (by decide)]
    | 0 | 2 | 3 | 5 | 6 | 7 | _ + 8 => rfl
  simp only [Sym, symz, pl, b]
end ByteValidator.ReferenceRows
