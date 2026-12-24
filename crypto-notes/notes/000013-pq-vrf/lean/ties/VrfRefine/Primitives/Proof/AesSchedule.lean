import VrfRefine.Primitives.Proof.AesBytes
/-! # The key schedule, four words at a time -/
namespace VrfRefine.Primitives.AesProof
open Faest (B8 bytesOf addBytes sbox keyExpansion rcon rotWord roundKey word_append)

/-- Four copies of a word. -/
def copies (w : BitVec 32) : BitVec 128 :=
  (w.setWidth 128 <<< 32 ||| w.setWidth 128) <<< 64 ||| (w.setWidth 128 <<< 32 ||| w.setWidth 128)
theorem bt_copies (w : BitVec 32) {j : ℕ} (h : j < 16) : bt (copies w) j = bt w (j % 4) := b8_ext fun i hi => by
  rw [bt_bit _ _ _ hi, bt_bit _ _ _ hi, show 8 * (j % 4) + i = (8 * j + i) % 32 by omega]
  have : 8 * j + i < 128 := by omega
  generalize 8 * j + i = p at *
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 32 ∧ p = r + 32 * q := ⟨p / 32, p % 32, by omega, by omega⟩
  have hq : q < 4 := by omega
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  simp only [copies, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  interval_cases q <;>
    simp [hr, show r < 64 by omega, show r < 128 by omega, show r + 32 < 64 by omega,
      show r + 32 < 128 by omega, show r + 64 < 128 by omega, show r + 96 < 128 by omega, show r + 96 - 64 = r + 32 by omega]
/-- The S-box on each byte of a word. -/
def subW (w : BitVec 32) : BitVec 32 := (aesLast (copies w) 0).setWidth 32
theorem bt_zero {n : ℕ} (j : ℕ) : bt (0 : BitVec n) j = 0 := b8_ext fun i h => by rw [bt_bit _ _ _ h, zero_bit]; simp
theorem b8_add_zero (a : B8) : a + 0 = a := b8_ext fun i _ => by rw [add_bit, zero_bit, Bool.xor_false]
theorem bt_subW (w : BitVec 32) {j : ℕ} (h : j < 4) : bt (subW w) j = sbox (bt w j) := by
  rw [subW, bt_setWidth _ _ _ (by omega), bt_aesLast _ _ (by omega), bt_zero, b8_add_zero,
    bt_copies _ (by unfold src; omega), show src j % 4 = j by unfold src; omega]
theorem bt_turn (w : BitVec 32) {j : ℕ} (h : j < 4) : bt (w.rotateRight 8) j = bt w ((j + 1) % 4) := b8_ext fun i hi => by
  rw [bt_bit _ _ _ hi, bt_bit _ _ _ hi, BitVec.getLsbD_rotateRight]
  by_cases c : j < 3
  · simp only [show 8 * j + i < 32 - 8 % 32 by omega, decide_true, if_true]; congr 1; omega
  · simp only [show ¬ 8 * j + i < 32 - 8 % 32 by omega, show 8 * j + i < 32 by omega, decide_true, if_false,
      Bool.true_and]
    congr 1; omega
/-- The bytes of a word. -/
def four (w : BitVec 32) : List B8 := [bt w 0, bt w 1, bt w 2, bt w 3]
/-- The running sums of the four words of old, from w. -/
def spread (old : BitVec 128) (w : BitVec 32) : BitVec 128 :=
  (old ^^^ w.setWidth 128 ^^^ (old ^^^ w.setWidth 128) <<< 32) ^^^ (old ^^^ w.setWidth 128 ^^^ (old ^^^ w.setWidth 128) <<< 32) <<< 64
theorem word_bytesOf (x : BitVec 128) {c : ℕ} (h : c < 4) :
    Faest.word (bytesOf x) c = [bt x (4 * c), bt x (4 * c + 1), bt x (4 * c + 2), bt x (4 * c + 3)] := by
  rw [Faest.word_eq _ _ (by rw [bytesOf_len]; omega)]
  simp only [bytesOf_getD _ (by omega : 4 * c < 16), bytesOf_getD _ (by omega : 4 * c + 1 < 16),
    bytesOf_getD _ (by omega : 4 * c + 2 < 16), bytesOf_getD _ (by omega : 4 * c + 3 < 16)]
theorem bt_spread (old : BitVec 128) (w : BitVec 32) {j : ℕ} (h : j < 16) :
    bt (spread old w) j = bt old j + if j < 4 then bt w j else bt (spread old w) (j - 4) := by
  have s (j) (h : j < 16) : bt (old ^^^ w.setWidth 128) j = bt old j + if j < 4 then bt w j else 0 := by
    rw [bt_xor, bt_setWidth _ _ _ (by omega)]
    split_ifs
    · rfl
    · rw [bt_high w j (by omega)]
  generalize hu : old ^^^ w.setWidth 128 = u at s
  have e (j) (h : j < 16) : bt (spread old w) j = (bt u j + if j < 4 then 0 else bt u (j - 4)) +
      if j < 8 then 0 else bt u (j - 8) + if j - 8 < 4 then 0 else bt u (j - 8 - 4) := by
    rw [spread, hu, bt_xor, bt_xor, bt_shl _ 4 _ (by omega), bt_shl _ 8 _ (by omega), bt_xor _ _ (j - 8), bt_shl _ 4 _ (by omega)]
  rw [e _ h, e _ (by omega : j - 4 < 16)]
  interval_cases j <;>
    simp only [s, Nat.reduceLT, Nat.reduceSub, if_true, if_false, Nat.zero_sub, Nat.lt_irrefl] <;> grind
theorem word_flat (K : List (BitVec 128)) {m c : ℕ} (hm : m < K.length) (h : c < 4) :
    Faest.word (flat K) (4 * m + c) = Faest.word (bytesOf (K.getD m 0)) c := by
  rw [← roundKey_flat _ hm, Faest.word, Faest.word, roundKey, List.drop_take, List.take_take, List.drop_drop,
    show min 4 (4 * 4 - 4 * c) = 4 by omega, show 4 * 4 * m + 4 * c = 4 * (4 * m + c) by omega]
/-- One step of KeyExpansion, and the word that it adds to the word Nk places back. -/
def tmp (Nk : ℕ) (k : List B8) (i : ℕ) : List B8 :=
  let t := Faest.word k (i - 1)
  let t := if i % Nk = 0 then addBytes ((rotWord t).map sbox) [rcon (i / Nk - 1), 0, 0, 0] else t
  if Nk > 6 ∧ i % Nk = 4 then t.map sbox else t
def grow (Nk : ℕ) (k : List B8) (i : ℕ) : List B8 := k ++ addBytes (Faest.word k (i - Nk)) (tmp Nk k i)
/-- The round constant as a word. -/
def rc (j : ℕ) : BitVec 32 := (rcon j).val.setWidth 32
/-- The word that starts round key i, for a key of n blocks. -/
def first (n : ℕ) (K : List (BitVec 128)) (i : ℕ) : BitVec 32 :=
  let w := subW ((K.getD (i - 1) 0 >>> 96).setWidth 32)
  if i % n = 0 then w.rotateRight 8 ^^^ rc (i / n - 1) else w
theorem tmp_first {n : ℕ} (hn : n = 1 ∨ n = 2) (K : List (BitVec 128)) (h : n ≤ K.length) :
    tmp (4 * n) (flat K) (4 * K.length) = four (first n K K.length) := by
  have r0 (j) : bt (rc j) 0 = rcon j := b8_ext fun i hi => by rw [bt_bit _ _ _ hi, rc, BitVec.getLsbD_setWidth]; simp; omega
  have r1 (j t) : t < 3 → bt (rc j) (t + 1) = 0 := fun _ => by rw [rc, bt_setWidth _ _ _ (by omega), bt_high _ _ (by omega)]
  have top (x : BitVec 128) (t) : t < 4 → bt ((x >>> 96).setWidth 32) t = bt x (t + 12) := fun _ => by
    rw [bt_setWidth _ _ _ (by omega), bt_shr x 12]
  unfold tmp first four
  rw [show 4 * K.length - 1 = 4 * (K.length - 1) + 3 by omega, word_flat _ (by omega) (by omega), word_bytesOf _ (by omega),
    Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ (by omega)]
  by_cases c : K.length % n = 0
  · simp [c, bt_xor, bt_turn, bt_subW, r0, r1, top, rotWord, addBytes]
  · obtain rfl : n = 2 := hn.resolve_left fun e => c (e ▸ Nat.mod_one _)
    simp [show K.length % 2 = 1 by omega, bt_subW, top]
theorem grow_four {n : ℕ} (hn : n = 1 ∨ n = 2) (K : List (BitVec 128)) (h : n ≤ K.length) :
    (List.range' (4 * K.length) 4).foldl (grow (4 * n)) (flat K) =
      flat (K ++ [spread (K.getD (K.length - n) 0) (first n K K.length)]) := by
  have hl := flat_len K
  set y := spread (K.getD (K.length - n) 0) (first n K K.length) with hy
  have key (c) (hc : c < 4) : grow (4 * n) (flat K ++ (bytesOf y).take (4 * c)) (4 * K.length + c) =
      flat K ++ (bytesOf y).take (4 * (c + 1)) := by
    rw [grow, word_append _ _ _ (by omega), show 4 * K.length + c - 4 * n = 4 * (K.length - n) + c by omega,
      word_flat _ (by omega) hc, Faest.take_succ_word, List.append_assoc, word_bytesOf _ hc, word_bytesOf _ hc]
    congr 2
    rcases c with _ | c
    · rw [Nat.mul_zero, List.take_zero, List.append_nil, Nat.add_zero (4 * _), tmp_first hn K h]
      simp only [four, addBytes, List.zipWith_cons_cons, List.zipWith_nil_left]
      congr 1 <;> [skip; congr 1] <;> [skip; skip; congr 1] <;> [skip; skip; skip; congr 1] <;>
        rw [hy, bt_spread _ _ (by omega), if_pos (by omega)]
    · have : Faest.word (flat K ++ (bytesOf y).take (4 * (c + 1))) (4 * K.length + (c + 1) - 1) = Faest.word (bytesOf y) c := by
        rw [Faest.word, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_take, List.take_take, hl,
          show 4 * (4 * K.length + (c + 1) - 1) - 16 * K.length = 4 * c by omega, show min 4 (4 * (c + 1) - 4 * c) = 4 by omega,
          Faest.word]
      rw [tmp, if_neg (by rcases hn with rfl | rfl <;> omega), if_neg (by rcases hn with rfl | rfl <;> omega), this,
        word_bytesOf _ (by omega)]
      simp only [addBytes, List.zipWith_cons_cons, List.zipWith_nil_left]
      congr 1 <;> [skip; congr 1] <;> [skip; skip; congr 1] <;> [skip; skip; skip; congr 1] <;>
        (rw [eq_comm, hy, bt_spread _ _ (by omega), if_neg (by omega)]; rfl)
  have k0 := key 0 (by omega)
  rw [Nat.mul_zero, List.take_zero, List.append_nil, Nat.add_zero] at k0
  simp only [List.range', List.foldl_cons, List.foldl_nil]
  rw [k0, key 1 (by omega), Nat.add_assoc, key 2 (by omega), Nat.add_assoc, key 3 (by omega), List.take_of_length_le (by rw [bytesOf_len])]
  simp [flat]
/-- The key K₀ and the m round keys after it. -/
def schedule (n : ℕ) (K₀ : List (BitVec 128)) : ℕ → List (BitVec 128)
  | 0 => K₀
  | m + 1 => schedule n K₀ m ++ [spread ((schedule n K₀ m).getD m 0) (first n (schedule n K₀ m) (n + m))]
theorem schedule_len (K₀ : List (BitVec 128)) (n m : ℕ) : (schedule n K₀ m).length = K₀.length + m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [schedule, ih, Nat.add_assoc]
theorem flat_schedule {n : ℕ} (hn : n = 1 ∨ n = 2) (K₀ : List (BitVec 128)) (h : K₀.length = n) (m : ℕ) :
    (List.range' (4 * n) (4 * m)).foldl (grow (4 * n)) (flat K₀) = flat (schedule n K₀ m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hl : (schedule n K₀ m).length = n + m := by rw [schedule_len, h]
    have := grow_four hn (schedule n K₀ m) (by omega)
    rw [hl, Nat.add_sub_cancel_left] at this
    rw [Nat.mul_succ, ← List.range'_append_1, List.foldl_append, ih, schedule, ← this, Nat.mul_add]
theorem keyExpansion_eq {n : ℕ} (hn : n = 1 ∨ n = 2) (K₀ : List (BitVec 128)) (h : K₀.length = n) (R : ℕ) :
    keyExpansion (4 * n) 4 R (flat K₀) = flat (schedule n K₀ (R + 1 - n)) := by
  rw [← flat_schedule hn K₀ h, Nat.mul_sub]; rfl
end VrfRefine.Primitives.AesProof
