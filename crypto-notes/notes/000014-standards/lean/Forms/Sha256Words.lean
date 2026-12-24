import Forms.Sha256Bits

/-! SHA-256 of the library on arrays of machine words. -/
namespace Agree.Sha2
open Standards Standards.Fips180

def rr (x n : UInt32) : UInt32 := x >>> n ||| x <<< (32 - n)

theorem rr_eq (x : UInt32) (n : Nat) (h : 0 < n ∧ n < 32 := by decide) :
    (rr x (.ofNat n)).toBitVec = ROTR n x.toBitVec := by
  have : ∀ n < 32, 0 < n → ((UInt32.ofNat n).toBitVec % 32).toNat = n ∧
    ((32 - UInt32.ofNat n).toBitVec % 32).toNat = 32 - n := by decide
  simp only [rr, ROTR, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq', this n h.2 h.1]

theorem σ0_eq (x : UInt32) : (rr x 7 ^^^ rr x 18 ^^^ x >>> 3).toBitVec = SHA256.σ0 x.toBitVec := by
  rw [SHA256.σ0, ← rr_eq _ 7, ← rr_eq _ 18]; rfl
theorem σ1_eq (x : UInt32) : (rr x 17 ^^^ rr x 19 ^^^ x >>> 10).toBitVec = SHA256.σ1 x.toBitVec := by
  rw [SHA256.σ1, ← rr_eq _ 17, ← rr_eq _ 19]; rfl
theorem Sigma0_eq (x : UInt32) : (rr x 2 ^^^ rr x 13 ^^^ rr x 22).toBitVec = SHA256.Sigma0 x.toBitVec := by
  rw [SHA256.Sigma0, ← rr_eq _ 2, ← rr_eq _ 13, ← rr_eq _ 22]; rfl
theorem Sigma1_eq (x : UInt32) : (rr x 6 ^^^ rr x 11 ^^^ rr x 25).toBitVec = SHA256.Sigma1 x.toBitVec := by
  rw [SHA256.Sigma1, ← rr_eq _ 6, ← rr_eq _ 11, ← rr_eq _ 25]; rfl

theorem word_eq (a b c d : UInt8) :
    (a.toUInt32 <<< 24 ||| b.toUInt32 <<< 16 ||| c.toUInt32 <<< 8 ||| d.toUInt32).toBitVec =
      .ofNat 32 (natOfBytesBE [a.toBitVec, b.toBitVec, c.toBitVec, d.toBitVec]) := by
  rw [← natOfBitsMsb_bitsOfBytesMsb]
  refine .trans ?_ ((word_bitsMsb (a.toBitVec ++ b.toBitVec ++ c.toBitVec ++ d.toBitVec)).symm.trans
    (congrArg (fun X => BitVec.ofNat 32 (natOfBitsMsb X)) ?_))
  · ext i hi
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq',
      ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append, show (UInt32.toBitVec 24 % 32).toNat = 24 from rfl,
      show (UInt32.toBitVec 16 % 32).toNat = 16 from rfl, show (UInt32.toBitVec 8 % 32).toNat = 8 from rfl]
    have z (x : BitVec 8) (j) (h : 8 ≤ j) := BitVec.getLsbD_of_ge x j h
    have : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i := by omega
    rcases this with h | h | h | h <;> simp (disch := omega) [z, decide_eq_true, decide_eq_false, if_pos, if_neg, Nat.sub_sub]
  · simp only [bitsMsb_append (m := 24) (n := 8), bitsMsb_append (m := 16) (n := 8), bitsMsb_append (m := 8) (n := 8),
      Vector.toList_append, bitsOfBytesMsb_cons, bitsOfBytesMsb_nil, List.append_nil, List.append_assoc]

abbrev bytes8 (m : List UInt8) : Bytes := m.map (·.toBitVec)
abbrev words32 (s : Array UInt32) : List (Word 32) := s.toList.map (·.toBitVec)

theorem push_eq (W : Nat → Word 32) (g : Array UInt32 → Nat → UInt32) (n a : Nat) (w : Array UInt32)
    (hg : ∀ w : Array UInt32, ∀ t, a ≤ t → t < a + n → (∀ u < t, w[u]!.toBitVec = W u) → (g w t).toBitVec = W t)
    (hw : w.size = a ∧ ∀ u < a, w[u]!.toBitVec = W u) :
    ((List.range' a n).foldl (fun w t => w.push (g w t)) w).size = a + n ∧
      ∀ u < a + n, ((List.range' a n).foldl (fun w t => w.push (g w t)) w)[u]!.toBitVec = W u := by
  induction n generalizing a w with
  | zero => exact hw
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons, show a + (n + 1) = a + 1 + n by omega]
    refine ih _ _ (fun w t _ _ => hg w t (by omega) (by omega)) ⟨by simp [hw.1], fun u hu => ?_⟩
    by_cases e : u = a
    · rw [e, ← hg w a (by omega) (by omega) hw.2]; simp [← hw.1]
    · rw [← hw.2 u (by omega), getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by omega), Array.getElem_push_lt]

/-- The message schedule of the block at byte `p`, in two loops. -/
def words (b : Array UInt8) (p : Nat) : Array UInt32 :=
  (List.range' 16 48).foldl (fun w i => w.push (w[i - 16]! + (rr w[i - 15]! 7 ^^^ rr w[i - 15]! 18 ^^^ w[i - 15]! >>> 3) +
      w[i - 7]! + (rr w[i - 2]! 17 ^^^ rr w[i - 2]! 19 ^^^ w[i - 2]! >>> 10)))
    ((List.range' 0 16).foldl (fun w i => w.push (b[p + 4 * i]!.toUInt32 <<< 24 ||| b[p + 4 * i + 1]!.toUInt32 <<< 16 |||
      b[p + 4 * i + 2]!.toUInt32 <<< 8 ||| b[p + 4 * i + 3]!.toUInt32)) #[])

/-- One block, if `r` holds the working variables after the 64 steps. -/
theorem block_eq {s r : Array UInt32} {H : Eight} (hs : words32 s = H.vec.toList) {P : List UInt8} {i : Nat}
    (hi : 64 * i + 64 ≤ P.length) (hr : words32 r = (Eight.vec ((List.range 64).foldl (fun s t =>
      SHA256.round (SHA256.K.toArray.getD t 0) (words P.toArray (64 * i))[t]!.toBitVec s) H)).toList) :
    words32 (s.zipWith (· + ·) r) = (SHA256.processBlock H.vec (block64 (bytes8 P) i)).toList := by
  obtain ⟨W, hW⟩ : ∃ W : Nat → Word 32, ∀ t (h : t < 64), W t = (SHA256.schedule (block64 (bytes8 P) i) 64)[t] :=
    ⟨fun t => if h : t < 64 then _ else 0, fun _ h => dif_pos h⟩
  have first (t) (h : t < 16) : W t = (block64 (bytes8 P) i)[t] := by
    rw [hW t (by omega), SHA256.getElem_schedule, dif_pos (by omega)]
  have next (t) (h : 16 ≤ t) (h' : t < 64) :
      W t = SHA256.σ1 (W (t - 2)) + W (t - 7) + SHA256.σ0 (W (t - 15)) + W (t - 16) := by
    rw [hW t h', SHA256.getElem_schedule, dif_neg (by omega), hW _ (by omega), hW _ (by omega), hW _ (by omega),
      hW _ (by omega)]
  have : ∀ u < 16 + 48, (words P.toArray (64 * i))[u]!.toBitVec = W u := by
    rw [words]
    refine (push_eq W _ 48 16 _ (fun w t h1 h2 h => ?_) (push_eq W _ 16 0 _ (fun _ t _ h _ => ?_) ⟨rfl, nofun⟩)).2
    · rw [next t h1 h2, ← h _ (by omega), ← h _ (by omega), ← h _ (by omega), ← h (t - 16) (by omega)]
      simp only [UInt32.toBitVec_add, σ0_eq, σ1_eq]
      ac_rfl
    · rw [word_eq, first t (by omega), block64, Vector.getElem_ofFn]
      refine congrArg (fun X => BitVec.ofNat 32 (natOfBytesBE X)) (List.ext_getElem (by simp; omega) fun j hj _ => ?_)
      match j with
      | 0 | 1 | 2 | 3 => simp (disch := omega) [List.getElem?_eq_getElem]
      | j + 4 => simp at hj; omega
  rw [processBlock_vec _ _ _ (fun t h => (this t (by omega)).trans (first t h)) fun t h h' => by
    rw [this t h', this _ (by omega), this _ (by omega), this _ (by omega), this _ (by omega), next t h h']]
  generalize List.foldl _ _ (List.range 64) = z at hr ⊢
  have e : words32 (s.zipWith (· + ·) r) = List.zipWith (· + ·) (words32 s) (words32 r) := by
    simp [words32, List.map_zipWith, List.zipWith_map]
  rw [e, hs, hr]
  simp [Eight.vec, Eight.add]

/-- An array of eight words, by its entries. -/
def eight (s : Array UInt32) : Eight := (s[0]!.toBitVec, s[1]!.toBitVec, s[2]!.toBitVec, s[3]!.toBitVec,
  s[4]!.toBitVec, s[5]!.toBitVec, s[6]!.toBitVec, s[7]!.toBitVec)

theorem eight_eq {s : Array UInt32} {H : Vector (Word 32) 8} (hs : words32 s = H.toList) : (eight s).vec = H := by
  have : s.toList.length = 8 := by simpa using congrArg List.length hs
  match s, this with
  | ⟨[_, _, _, _, _, _, _, _]⟩, _ => exact Vector.toList_inj.1 hs

/-- The blocks of `P` in turn, by a function `blk` that processes one. -/
theorem blocks_eq {blk : Array UInt32 → Array UInt8 → Nat → Array UInt32} {P : List UInt8}
    (h : ∀ s (H : Vector (Word 32) 8), words32 s = H.toList → ∀ i, 64 * i + 64 ≤ P.length →
      words32 (blk s P.toArray (64 * i)) = (SHA256.processBlock H (block64 (bytes8 P) i)).toList)
    (L : List Nat) (hL : ∀ i ∈ L, i < P.length / 64) (s : Array UInt32) (H : Vector (Word 32) 8)
    (hs : words32 s = H.toList) : words32 (L.foldl (fun s i => blk s P.toArray (64 * i)) s) =
      (L.foldl (fun H i => SHA256.processBlock H (block64 (bytes8 P) i)) H).toList := by
  induction L generalizing s H with
  | nil => exact hs
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.forall_mem_cons.1 hL
    exact ih hL _ _ (h s H hs i (by omega))

/-- The blocks of `m` and of the padding, after `k` bytes that gave the hash value `H`. -/
def hashFrom (H : Vector (Word 32) 8) (k : Nat) (m : Bytes) : Vector (Word 32) 8 :=
  let P := m ++ [0x80] ++ .replicate ((119 - m.length % 64) % 64) 0 ++
    (bytesBE (n := 8) (.ofNat _ (8 * (k + m.length)))).toList
  (List.range (P.length / 64)).foldl (fun H i => SHA256.processBlock H (block64 P i)) H

theorem hashFrom_zero (H m) : hashFrom H 0 m = hash64 H m := by rw [hashFrom, Nat.zero_add]; rfl

theorem hashFrom_block (H) {Q : Bytes} (hQ : Q.length = 64) (m : Bytes) :
    hashFrom (SHA256.processBlock H (block64 Q 0)) 64 m = hash64 H (Q ++ m) := by
  simp only [hash64, hashFrom, pad64, List.append_assoc Q, List.length_append (as := Q), hQ, Nat.add_mod_left,
    Nat.add_div_left _ (show 0 < 64 by omega), List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  generalize m ++ _ ++ _ ++ _ = P
  have e0 : block64 (Q ++ P) 0 = block64 Q 0 := Vector.ext fun j hj => by
    simp only [block64, Vector.getElem_ofFn]
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  have e (i) : block64 (Q ++ P) (i + 1) = block64 P i := Vector.ext fun j hj => by
    simp only [block64, Vector.getElem_ofFn]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hQ]
    congr 4; omega
  simp only [e0, Nat.succ_eq_add_one, e]

end Agree.Sha2
