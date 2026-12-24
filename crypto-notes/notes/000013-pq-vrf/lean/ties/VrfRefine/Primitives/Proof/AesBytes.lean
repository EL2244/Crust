import VrfRefine.Primitives.Statement
import Faest.Proof.CSKey
/-! # AES on blocks of 128 bits: bytes, rounds and the key schedule -/
namespace VrfRefine.Primitives.AesProof
open Faest (B8 ofBytes bytesOf addBytes mixColumns subShift encrypt sbox tab roundKey roundState keyExpansion rcon)

/-! ## Bytes -/
/-- Byte j. -/
def bt {n : ℕ} (x : BitVec n) (j : ℕ) : B8 := ⟨x.extractLsb' (8 * j) 8⟩
theorem b8_ext {a b : B8} (h : ∀ i < 8, a.val.getLsbD i = b.val.getLsbD i) : a = b := by
  cases a; cases b; congr 1; exact Faest.bv_ext h
theorem bt_bit {n : ℕ} (x : BitVec n) (j i : ℕ) (h : i < 8) : (bt x j).val.getLsbD i = x.getLsbD (8 * j + i) := by
  simp [bt, h]
theorem add_bit (a b : B8) (i : ℕ) : (a + b).val.getLsbD i = (a.val.getLsbD i ^^ b.val.getLsbD i) := BitVec.getLsbD_xor
theorem zero_bit (i : ℕ) : (0 : B8).val.getLsbD i = false := BitVec.getLsbD_zero
theorem bt_ext {x y : BitVec 128} (h : ∀ j < 16, bt x j = bt y j) : x = y := Faest.bv_ext fun p hp => by
  have := congrArg (fun b : B8 => b.val.getLsbD (p % 8)) (h (p / 8) (by omega))
  simpa only [bt_bit _ _ _ (Nat.mod_lt p (by omega)), Nat.div_add_mod] using this
theorem bt_xor {n : ℕ} (x y : BitVec n) (j : ℕ) : bt (x ^^^ y) j = bt x j + bt y j :=
  b8_ext fun i h => by simp only [add_bit, bt_bit _ _ _ h, BitVec.getLsbD_xor]
theorem bt_shl {n : ℕ} (x : BitVec n) (m j : ℕ) (hj : 8 * j + 8 ≤ n) : bt (x <<< (8 * m)) j = if j < m then 0 else bt x (j - m) :=
  b8_ext fun i h => by
    split_ifs with c
    · rw [bt_bit _ _ _ h, zero_bit, BitVec.getLsbD_shiftLeft]; simp [show 8 * j + i < 8 * m by omega]
    · rw [bt_bit _ _ _ h, bt_bit _ _ _ h, BitVec.getLsbD_shiftLeft, show 8 * j + i - 8 * m = 8 * (j - m) + i by omega]
      simp [show 8 * j + i < n by omega, show ¬ 8 * j + i < 8 * m by omega]
theorem bt_shr {n : ℕ} (x : BitVec n) (m j : ℕ) : bt (x >>> (8 * m)) j = bt x (j + m) :=
  b8_ext fun i h => by rw [bt_bit _ _ _ h, bt_bit _ _ _ h, BitVec.getLsbD_ushiftRight]; congr 1; omega
theorem bt_setWidth {n : ℕ} (x : BitVec n) (m j : ℕ) (hj : 8 * j + 8 ≤ m) : bt (x.setWidth m) j = bt x j :=
  b8_ext fun i h => by rw [bt_bit _ _ _ h, bt_bit _ _ _ h, BitVec.getLsbD_setWidth]; simp [show 8 * j + i < m by omega]
theorem bt_high {n : ℕ} (x : BitVec n) (j : ℕ) (hj : n ≤ 8 * j) : bt x j = 0 :=
  b8_ext fun i h => by rw [bt_bit _ _ _ h, zero_bit, BitVec.getLsbD_of_ge _ _ (by omega)]
theorem bytesOf_len (x : BitVec 128) : (bytesOf x).length = 16 := Faest.Enc.tab_length ..
theorem bytesOf_getD (x : BitVec 128) {j : ℕ} (h : j < 16) : (bytesOf x).getD j 0 = bt x j := Faest.Enc.tab_getD _ _ h
theorem bt_ofBytes (l : List B8) {j : ℕ} (h : j < 16) : bt (ofBytes 128 l) j = l.getD j 0 := b8_ext fun i hi => by
  rw [bt_bit _ _ _ hi, ofBytes, Faest.getLsbD_bvOfFn, show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]
  simp [show 8 * j + i < 128 by omega]
theorem bytesOf_ofBytes {l : List B8} (h : l.length = 16) : bytesOf (ofBytes 128 l) = l :=
  Faest.Enc.tab_eq 0 h fun _ hi => bt_ofBytes l hi
theorem addBytes_getD {a b : List B8} {j : ℕ} (ha : j < a.length) (hb : j < b.length) :
    (addBytes a b).getD j 0 = a.getD j 0 + b.getD j 0 := by
  simp [addBytes, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
theorem bytesOf_xor (x y : BitVec 128) : bytesOf (x ^^^ y) = addBytes (bytesOf x) (bytesOf y) :=
  Faest.Enc.tab_eq 0 (by simp [Faest.addBytes_length, bytesOf_len]) fun j hj => by
    rw [addBytes_getD (by rwa [bytesOf_len]) (by rwa [bytesOf_len]), bytesOf_getD _ hj, bytesOf_getD _ hj]; exact bt_xor ..

/-! ## Rounds -/
/-- The place that ShiftRows reads for place j. -/
def src (j : ℕ) : ℕ := 4 * ((j / 4 + j % 4) % 4) + j % 4
theorem subShift_getD (x : BitVec 128) {j : ℕ} (h : j < 16) : (subShift 4 (bytesOf x)).getD j 0 = sbox (bt x (src j)) := by
  have : src j < 16 := by unfold src; omega
  rw [subShift, Faest.shiftRows, Faest.Enc.tab_getD _ _ h, ← bytesOf_getD _ this]
  rw [Faest.rowShift, if_pos (.inl (by omega)), ← src]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (bytesOf_len x ▸ this)]
open Standards.Fips197 in
theorem bt_added (s : ℕ → Standards.Byte) (k : BitVec 128) {j : ℕ} (h : j < 16) :
    bt (aesBlock (toBlock (ADDROUNDKEY (Agree.Aes.state s) (columns (aesState k))))) j = (⟨s j⟩ : B8) + bt k j := by
  rw [aesBlock, bt_ofBytes _ h]
  simp [h, toBlock, ADDROUNDKEY, Agree.Aes.state, aesState, toState, Standards.bytesLE, Nat.mod_add_div]
  rfl
open Standards.Fips197 in
theorem aesState_eq (x : BitVec 128) : aesState x = Agree.Aes.state fun i => (bt x i).val :=
  State.ext fun r c => by simp [aesState, toState, Agree.Aes.state, Standards.bytesLE, bt]
theorem sub_eq (x : BitVec 128) {j : ℕ} (h : j < 16) : Agree.Aes.subShift (fun i => (bt x i).val) j = (sbox (bt x (src j))).val := by
  rw [Agree.Aes.subShift, show (j + 4 * (j % 4)) % 16 = src j by unfold src; omega]; rfl
theorem bt_aesLast (x k : BitVec 128) {j : ℕ} (h : j < 16) : bt (aesLast x k) j = sbox (bt x (src j)) + bt k j := by
  rw [aesLast, aesState_eq x, Agree.Aes.subShift_eq, bt_added _ _ h, sub_eq _ h]
theorem aesLast_eq (x k : BitVec 128) : aesLast x k = ofBytes 128 (addBytes (subShift 4 (bytesOf x)) (bytesOf k)) :=
  bt_ext fun j h => by
    rw [bt_aesLast _ _ h, bt_ofBytes _ h, addBytes_getD (by rwa [Faest.subShift_length]) (by rwa [bytesOf_len]),
      subShift_getD _ h, bytesOf_getD _ h]
/-- The place t rows below place j in its column. -/
def below (j t : ℕ) : ℕ := 4 * (j / 4) + (j % 4 + t) % 4
theorem bt_aesRound (x k : BitVec 128) {j : ℕ} (h : j < 16) : bt (aesRound x k) j =
    Faest.byte 2 * sbox (bt x (src (below j 0))) + Faest.byte 3 * sbox (bt x (src (below j 1))) +
      sbox (bt x (src (below j 2))) + sbox (bt x (src (below j 3))) + bt k j := by
  have e (t : ℕ) : Agree.Aes.subShift (fun i => (bt x i).val) (j / 4 * 4 + (j + t) % 4) = (sbox (bt x (src (below j t)))).val := by
    rw [← sub_eq x (by unfold below; omega)]; congr 1; unfold below; omega
  rw [aesRound, aesState_eq x, Agree.Aes.subShift_eq, Agree.Aes.mix_eq, bt_added _ _ h, Agree.Aes.mix]
  simp only [e]
  exact congrArg (fun b => (⟨b ^^^ _ ^^^ _⟩ : B8) + _) (congr (congrArg HXor.hXor (Faest.AESForm.mul_eq (Faest.byte 2) _))
    (Faest.AESForm.mul_eq (Faest.byte 3) _)).symm
theorem bytesOf_aesRound (x k : BitVec 128) :
    bytesOf (aesRound x k) = addBytes (mixColumns 4 (subShift 4 (bytesOf x))) (bytesOf k) :=
  Faest.Enc.tab_eq 0 (by simp [Faest.addBytes_length, bytesOf_len, Faest.mixColumns_length]) fun j h => by
    have e (t : ℕ) := subShift_getD x (j := below j t) (by unfold below; omega)
    refine (bt_aesRound x k h).trans ?_
    rw [addBytes_getD (by rwa [Faest.mixColumns_length]) (by rwa [bytesOf_len]), mixColumns,
      Faest.Enc.tab_getD _ _ h, bytesOf_getD _ h, ← e, ← e, ← e, ← e]
    rfl
/-- The bytes of a list of blocks. -/
def flat (K : List (BitVec 128)) : List B8 := K.flatMap bytesOf
theorem flat_len (K : List (BitVec 128)) : (flat K).length = 16 * K.length := by
  induction K with
  | nil => rfl
  | cons a K ih => rw [flat, List.flatMap_cons, List.length_append, bytesOf_len, ← flat, ih, List.length_cons]; omega
theorem roundKey_flat (K : List (BitVec 128)) {j : ℕ} (h : j < K.length) : roundKey 4 (flat K) j = bytesOf (K.getD j 0) := by
  induction K generalizing j with
  | nil => simp at h
  | cons a K ih =>
    rw [flat, List.flatMap_cons, ← flat]
    cases j with
    | zero => simp [roundKey, bytesOf_len]
    | succ j =>
      rw [List.getD_cons_succ, ← ih (by simpa using h), roundKey, roundKey, List.drop_append, bytesOf_len,
        List.drop_eq_nil_of_le (by rw [bytesOf_len]; omega), List.nil_append]
      rfl
/-- The state after round r. -/
def after (K : List (BitVec 128)) (x : BitVec 128) : ℕ → BitVec 128
  | 0 => x ^^^ K.getD 0 0
  | r + 1 => aesRound (after K x r) (K.getD (r + 1) 0)
theorem bytesOf_after (K : List (BitVec 128)) (x : BitVec 128) {r : ℕ} (h : r < K.length) :
    bytesOf (after K x r) = roundState 4 (flat K) (bytesOf x) r := by
  induction r with
  | zero => rw [after, roundState, bytesOf_xor, roundKey_flat _ h]
  | succ r ih => rw [after, roundState, bytesOf_aesRound, ih (by omega), roundKey_flat _ h]
theorem encrypt_eq (K : List (BitVec 128)) (x : BitVec 128) {R : ℕ} (h : R < K.length) :
    ofBytes 128 (encrypt 4 R (flat K) (bytesOf x)) = aesLast (after K x (R - 1)) (K.getD R 0) := by
  rw [encrypt, aesLast_eq, bytesOf_after _ _ (by omega), roundKey_flat _ h]
open Standards Fips197 Faest.AESForm in
/-- A list of blocks is a key schedule, and the cipher under it is the rounds. -/
theorem cipher_iff (K : List (BitVec 128)) {R : ℕ} (h : K.length = R + 1) (E : BitVec 128 → BitVec 128) :
    (∃ w : Schedule R, w.flatten.toList = (K.flatMap fun b => (bytesLE (n := 16) b).toList) ∧
      E = fun x => aesBlock (CIPHER (bytesLE x) _ w)) ↔ E = fun x => ofBytes 128 (encrypt 4 R (flat K) (bytesOf x)) := by
  have m : (K.flatMap fun b => (bytesLE (n := 16) b).toList).map Faest.GF.mk = flat K := by
    rw [List.map_flatMap, flat]; exact congrArg (List.flatMap · K) (funext fun b => (bytesOf_eq (n := 16) b).symm)
  have e (w : Schedule R) (hw : w.flatten.toList = K.flatMap fun b => (bytesLE (n := 16) b).toList) :
      (fun x : BitVec 128 => aesBlock (CIPHER (bytesLE x) _ w)) = fun x => ofBytes 128 (encrypt 4 R (flat K) (bytesOf x)) :=
    funext fun x => by rw [← m, ← hw, bytesOf_eq (n := 16)]; exact congrArg (ofBytes 128) (Faest.AESForm.encrypt_eq _ w).symm
  refine ⟨fun ⟨w, hw, h⟩ => h.trans (e w hw), fun hE => ?_⟩
  have l := congrArg List.length m
  rw [List.length_map, flat_len, h] at l
  generalize (K.flatMap fun b => (bytesLE (n := 16) b).toList) = L at *
  have hw : (Vector.ofFn fun j : Fin (4 * (R + 1)) => Vector.ofFn fun r : Fin 4 => L[4 * j.val + r.val]'(by omega)).flatten.toList = L :=
    List.ext_getElem (by simp; omega) fun i _ _ => by simp [Nat.div_add_mod]
  exact ⟨_, hw, hE.trans (e _ hw).symm⟩
end VrfRefine.Primitives.AesProof
