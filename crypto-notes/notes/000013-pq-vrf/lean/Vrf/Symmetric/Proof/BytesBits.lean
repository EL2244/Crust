import Vrf.Symmetric.Statement.Bytes
import Vrf.Vole.Gadget.Proof.Words
/-! # Bits and bytes: round trips -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Common Vole AsconVrf
open Vrf.Math (bit Gf)
variable {ι : Type} [Fintype ι]

@[simp] theorem length_pack (n f) : (pack n f).length = n := by simp [pack]
@[simp] theorem length_put (n) (pos : ι → ℕ) (v) : (put n pos v).length = n := by simp [put]
@[simp] theorem length_str {n} (v : Bits (Fin n)) : (str v).length = (n + 7) / 8 := by simp [str]
@[simp] theorem length_word (n) : (word n).length = 4 := by simp [word]
@[simp] theorem length_block (y) : (block y).length = 40 := by simp [block]
@[simp] theorem length_elements {n} (a : Fin n → Gf 128) : (elements a).length = 16 * n := by simp [elements]
@[simp] theorem length_key (pk) : (key pk).length = 56 := by simp [key]
theorem bit_inj {a b i j : ℕ} : bit a i = bit b j ↔ a.testBit i = b.testBit j := by
  unfold bit; cases a.testBit i <;> cases b.testBit j <;> decide
theorem eq_of_bit {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : ∀ i < n, bit a i = bit b i) : a = b :=
  Nat.eq_of_testBit_eq fun i => bit_inj.1 <| (lt_or_ge i n).elim (h i) fun l => by rw [Math.bit_of_lt ha l, Math.bit_of_lt hb l]
theorem bit_number (n f j) : bit (number n f).val j = if j < n then f j else 0 := by
  split
  · next l =>
    have : ∀ a : F2, (if a = 1 then 1 else 0) = a := by decide
    simpa [number, this] using Crt.bit_ofBits (fun j : Fin n => decide (f j = 1)) ⟨j, l⟩
  · exact Math.bit_of_lt (number n f).2 (by omega)
theorem bitAt_pack {n k : ℕ} (f) : bitAt (pack n f) k = if k < 8 * n then f k else 0 := by
  unfold bitAt pack; split
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    refine (bit_number 8 _ _).trans ?_
    rw [if_pos (by omega), Nat.div_add_mod]
  · rw [List.getD_eq_default _ _ (by simp; omega)]; simp [bit]
theorem bitAt_append (x y : Bytes) (k) : bitAt (x ++ y) k = if k < 8 * x.length then bitAt x k else bitAt y (k - 8 * x.length) := by
  unfold bitAt; split
  · rw [List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega), show (k - 8 * x.length) / 8 = k / 8 - x.length by omega,
      show (k - 8 * x.length) % 8 = k % 8 by omega]
theorem bitAt_drop (x : Bytes) (a k) : bitAt (x.drop a) k = bitAt x (8 * a + k) := by
  simp only [bitAt, List.getD_eq_getElem?_getD, List.getElem?_drop, show (8 * a + k) / 8 = a + k / 8 by omega,
    show (8 * a + k) % 8 = k % 8 by omega]
theorem bitAt_take (x : Bytes) (a k) : bitAt (x.take a) k = if k < 8 * a then bitAt x k else 0 := by
  simp only [bitAt, List.getD_eq_getElem?_getD, List.getElem?_take]
  by_cases l : k < 8 * a
  · rw [if_pos l, if_pos (by omega)]
  · rw [if_neg l, if_neg (by omega)]; simp [bit]
theorem ext_bitAt {x y : Bytes} (h : x.length = y.length) (e : ∀ k < 8 * x.length, bitAt x k = bitAt y k) : x = y := by
  refine List.ext_getElem h fun i a b => Fin.ext (eq_of_bit (n := 8) x[i].2 y[i].2 fun j l => ?_)
  have := e (8 * i + j) (by omega)
  rwa [bitAt, bitAt, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega, List.getD_eq_getElem _ _ a,
    List.getD_eq_getElem _ _ b] at this
theorem bitAt_put {n} {pos : ι → ℕ} (h : pos.Injective) (v) (i) (l : pos i < 8 * n) : bitAt (put n pos v) (pos i) = v i := by
  rw [put, bitAt_pack, if_pos l, Finset.sum_eq_single i] <;> simp +contextual [h.eq_iff]
theorem bitAt_put_of_ne {n} {pos : ι → ℕ} (v) {k} (h : ∀ i, pos i ≠ k) : bitAt (put n pos v) k = 0 := by
  simp [put, bitAt_pack, h]
/-- How to show that a string is a field. -/
theorem eq_put {n} {pos : ι → ℕ} (h : pos.Injective) {v} {x : Bytes} (l : x.length = n) (a : ∀ i, pos i < 8 * n → bitAt x (pos i) = v i)
    (b : ∀ k < 8 * n, (∀ i, pos i ≠ k) → bitAt x k = 0) : x = put n pos v := by
  refine ext_bitAt (by simp [l]) fun k lk => ?_
  rw [l] at lk
  by_cases e : ∃ i, pos i = k
  · obtain ⟨i, rfl⟩ := e; rw [a i lk, bitAt_put h v i lk]
  · rw [b k lk (not_exists.1 e), bitAt_put_of_ne v (not_exists.1 e)]
theorem put_injective {n} {pos : ι → ℕ} (h : pos.Injective) (l : ∀ i, pos i < 8 * n) : (put n pos).Injective :=
  fun v w e => funext fun i => by rw [← bitAt_put h v i (l i), e, bitAt_put h w i (l i)]
/-- A field that is read and written again. -/
theorem put_get {n} {pos : ι → ℕ} (h : pos.Injective) {x : Bytes} {a} (l : a + n ≤ x.length)
    (z : ∀ k < 8 * n, (∀ i, pos i ≠ k) → bitAt x (8 * a + k) = 0) : put n pos (get x a pos) = (x.drop a).take n :=
  (eq_put h (by simp; omega) (fun i m => by rw [bitAt_take, if_pos m, bitAt_drop, get])
    fun k m e => by rw [bitAt_take, if_pos m, bitAt_drop, z k m e]).symm
theorem put_get_onto {n} {pos : ι → ℕ} (h : pos.Injective) {x : Bytes} {a} (l : a + n ≤ x.length)
    (z : ∀ k < 8 * n, ∃ i, pos i = k) : put n pos (get x a pos) = (x.drop a).take n :=
  put_get h l fun k m e => ((z k m).elim e).elim
theorem str_get {n} (x : Bytes) (a) (h : a + n ≤ x.length) : str (get x a Fin.val : Bits (Fin (8 * n))) = (x.drop a).take n := by
  rw [str, show (8 * n + 7) / 8 = n by omega]
  exact put_get_onto Fin.val_injective h fun k l => ⟨⟨k, l⟩, rfl⟩
theorem bitAt_str {n} (v : Bits (Fin n)) (i : Fin n) : bitAt (str v) i = v i := bitAt_put Fin.val_injective v i (by omega)
theorem get_str {n} (v : Bits (Fin n)) : get (str v) 0 Fin.val = v := funext fun i => by simp [get, bitAt_str]
theorem str_injective {n} : Function.Injective (str (n := n)) := fun v w e => by rw [← get_str v, e, get_str]
theorem take_part (x : Bytes) (a n) : x.take a ++ (x.drop a).take n = x.take (a + n) := (List.take_add ..).symm
theorem key_keyAt {x : Bytes} (h : x.length = 56) : key (keyAt x) = x := by
  have a := str_get (n := 16) x 0 (by omega)
  have b := str_get (n := 20) x 16 (by omega)
  have c := str_get (n := 20) x 36 (by omega)
  refine (congrArg₂ _ (congrArg₂ _ a b) c).trans ?_
  rw [List.drop_zero, take_part, take_part, List.take_of_length_le h.le]
theorem key_injective : Function.Injective key := fun v w e => by
  unfold key at e
  obtain ⟨e, c⟩ := List.append_inj' e (by simp only [length_str])
  obtain ⟨a, b⟩ := List.append_inj' e (by simp only [length_str])
  exact Prod.ext (str_injective a) (Prod.ext (str_injective b) (str_injective c))
theorem keyAt_key (pk) : keyAt (key pk) = pk := key_injective (key_keyAt (length_key pk))
theorem flat_blockAt (f : ℕ → F2) {k : ℕ} (h : k < 320) : flat (blockAt f) k = f k := by
  simp only [flat, blockAt, Fin.ofNat, ZMod.val_natCast]; congr 1; omega
theorem block_blockAt {x : Bytes} (h : 40 ≤ x.length) : block (blockAt (bitAt x)) = x.take 40 :=
  ext_bitAt (by simp [h]) fun k l => by
    rw [length_block] at l; rw [block, bitAt_pack, bitAt_take, if_pos l, if_pos l, flat_blockAt _ l]
theorem blockAt_block (y) : blockAt (bitAt (block y)) = y := funext fun i => funext fun j => by
  have := i.2
  have := j.val_lt
  rw [blockAt, block, bitAt_pack, if_pos (by omega), flat]
  congr 1
  · exact Fin.ext (by simp only [Fin.ofNat]; omega)
  · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
theorem block_injective : Function.Injective block := fun v w e => by rw [← blockAt_block v, e, blockAt_block]
theorem toK_symm (a : Gf 128) (i : Fin 128) : toK.symm a i = bit a.word i := by
  have : Gf.rep a = Crt.ofBits 128 fun j => bit a.word j :=
    Crt.eq_of_coeff (Gf.degree_rep a) (Crt.degree_ofBits _) fun t => by rw [Crt.coeff_ofBits, Gf.rep_apply, Math.coeff_poly]
  have e : toK (fun j => bit a.word j) = a := (congrArg Gf.ev this.symm).trans (Gf.ev_rep a)
  exact congrFun (toK.symm_apply_eq.2 e.symm) i
theorem toK_apply (x : Cipher.Blk) (i : Fin 128) : bit (toK x).word i = x i := by rw [← toK_symm, toK.symm_apply_apply]
theorem word_number (x : Bytes) {a} (h : a + 4 ≤ x.length) :
    word (number 32 fun k => bitAt x (8 * a + k)).val = (x.drop a).take 4 :=
  ext_bitAt (by simp; omega) fun k l => by
    rw [length_word] at l; rw [word, bitAt_pack, bitAt_take, if_pos l, if_pos l, bit_number, if_pos l, bitAt_drop]
theorem word_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (e : word a = word b) : a = b :=
  eq_of_bit ha hb fun k l => by simpa [word, bitAt_pack, l] using congrArg (bitAt · k) e
/-- Places in rows of the same width. -/
theorem row_injective {α : Type} {w : ℕ} {f : α → ℕ} (h : f.Injective) : Function.Injective fun x : α × Fin w => w * f x.1 + x.2 :=
  fun ⟨a, i⟩ ⟨b, j⟩ e => by
    have := congrArg (· % w) e
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at this
    simp only [this, add_left_inj, mul_eq_mul_left_iff, i.pos.ne', or_false] at e
    exact Prod.ext (h e) (Fin.ext this)
theorem row_lt {w m a : ℕ} (i : Fin w) (h : a < m) : w * a + i < w * m :=
  (Nat.add_lt_add_left i.2 _).trans_le (Nat.mul_le_mul_left w h)
theorem row_onto {α : Type} {w m k : ℕ} {f : α → ℕ} (h : ∀ k < m, ∃ a, f a = k) (l : k < w * m) :
    ∃ x : α × Fin w, w * f x.1 + x.2 = k := by
  have p : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at l)
  obtain ⟨a, e⟩ := h (k / w) (Nat.div_lt_of_lt_mul l)
  exact ⟨(a, ⟨k % w, Nat.mod_lt _ p⟩), by simp [e, Nat.div_add_mod]⟩
theorem elements_injective {n} : Function.Injective (elements (n := n)) := fun a b e => funext fun i => toK.symm.injective <|
  funext fun j => congrFun (put_injective (row_injective Fin.val_injective) (fun x => by omega) e) (i, j)
theorem elements_at (x : Bytes) {a n} (h : a + 16 * n ≤ x.length) : elements (elementsAt x a n) = (x.drop a).take (16 * n) := by
  refine Eq.trans ?_ (put_get_onto (row_injective (w := 128) (Fin.val_injective (n := n))) h fun k l =>
    row_onto (m := n) (fun k l => ⟨⟨k, l⟩, rfl⟩) (by omega))
  unfold elements elementsAt
  congr 1; funext z; simp only [toK.symm_apply_apply, get]; congr 1; omega
end Vrf.Symmetric.Coded
