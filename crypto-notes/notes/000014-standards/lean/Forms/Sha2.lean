import Standards.Fips180.Lemmas

/-! SHA-2 of the library on whole bytes: the padding, the blocks, the message schedule by its recurrence, and the
digests. `processBlock_eq` of the library gives the rounds. -/
namespace Agree.Sha2
open Standards Standards.Fips180

theorem bits_zeros (k : Nat) : bitsOfBytesMsb (.replicate k 0) = .replicate (8 * k) false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', bitsOfBytesMsb_append, ih, Nat.mul_succ, ← List.replicate_append_replicate,
      show bitsOfBytesMsb [0] = .replicate 8 false by decide +kernel]

/-- The bytes of words, the most significant first. -/
def bytes {n : Nat} (H : List (BitVec (8 * n))) : Bytes := H.flatMap fun x => (bytesBE x).toList

theorem bits_bytes {n : Nat} (H : List (BitVec (8 * n))) :
    bitsOfBytesMsb (bytes H) = H.flatMap fun x => (bitsMsb x).toList := by
  induction H with
  | nil => rfl
  | cons x H ih => rw [bytes, List.flatMap_cons, bitsOfBytesMsb_append, bitsOfBytesMsb_bytesBE, ← bytes, ih]; rfl

theorem toList_eight {α : Type} (H : Vector α 8) : H.toList = [H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]] := by
  obtain ⟨⟨l⟩, h⟩ := H
  match l, h with
  | [_, _, _, _, _, _, _, _], _ => rfl

/-! ## Blocks of 64 bytes -/

def pad64 (m : Bytes) : Bytes :=
  m ++ [0x80] ++ .replicate ((119 - m.length % 64) % 64) 0 ++ (bytesBE (n := 8) (.ofNat _ (8 * m.length))).toList

theorem bits_pad64 (m : Bytes) (h) : bitsOfBytesMsb (pad64 m) = pad512 (bitsOfBytesMsb m) h := by
  obtain ⟨k, hk, hk', e⟩ := pad512_eq (bitsOfBytesMsb m) h
  rw [length_bitsOfBytesMsb] at hk
  rw [e, show k = 7 + 8 * ((119 - m.length % 64) % 64) by omega, ← List.replicate_append_replicate]
  simp only [pad64, bitsOfBytesMsb_append, bits_zeros, bitsOfBytesMsb_bytesBE, length_bitsOfBytesMsb, List.append_assoc,
    show bitsOfBytesMsb [0x80] = [1] ++ .replicate 7 0 by decide +kernel]
  rfl

/-- Block `i` of `P`. -/
def block64 (P : Bytes) (i : Nat) : Block 32 :=
  .ofFn fun j => .ofNat _ (natOfBytesBE ((P.drop (64 * i + 4 * j)).take 4))

/-- The final hash value from the initial one. -/
def hash64 (H0 : Vector (Word 32) 8) (m : Bytes) : Vector (Word 32) 8 :=
  (List.range ((pad64 m).length / 64)).foldl (fun H i => SHA256.processBlock H (block64 (pad64 m) i)) H0

theorem hash64_eq (H0) (m : Bytes) (h) :
    SHA256.hashComputation H0 (parse512 (pad512 (bitsOfBytesMsb m) h)) = hash64 H0 m := by
  rw [SHA256.hashComputation_eq, hash64, ← bits_pad64, ← List.foldl_map (f := block64 _)]
  congr 1
  refine List.ext_getElem (by simp; omega) fun i hi _ => Vector.ext fun j hj => ?_
  rw [Vector.getElem_toList, getElem_parse512, List.getElem_map, List.getElem_range, block64, Vector.getElem_ofFn,
    ← natOfBitsMsb_bitsOfBytesMsb, bitsOfBytesMsb_take, bitsOfBytesMsb_drop]
  congr 4; dsimp only; omega

theorem schedule64_eq (M : Block 32) (W : Nat → Word 32) (first : ∀ t (h : t < 16), W t = M[t])
    (next : ∀ t, 16 ≤ t → t < 64 → W t = SHA256.σ1 (W (t - 2)) + W (t - 7) + SHA256.σ0 (W (t - 15)) + W (t - 16))
    (t : Nat) (h : t < 64) : (SHA256.schedule M 64)[t] = W t := by
  induction t using Nat.strongRecOn with | ind t ih => ?_
  rw [SHA256.getElem_schedule M h]
  split
  · rw [first]
  · rw [next t (by omega) h, ih _ (by omega), ih _ (by omega), ih _ (by omega), ih _ (by omega)]

theorem SHA256_eq (m : Bytes) (h) : (SHA256.bytes m h).toList = bytes (n := 4) (hash64 SHA256.H0 m).toList := by
  refine bitsOfBytesMsb_inj ((bitsOfBytesMsb_bytesOfBitsMsb (n := 32) _).trans ?_)
  rw [bits_bytes, toList_eight, ← hash64_eq]
  exact toList_append8 ..

/-! ## Blocks of 128 bytes -/

def pad128 (m : Bytes) : Bytes :=
  m ++ [0x80] ++ .replicate ((239 - m.length % 128) % 128) 0 ++ (bytesBE (n := 16) (.ofNat _ (8 * m.length))).toList

theorem bits_pad128 (m : Bytes) (h) : bitsOfBytesMsb (pad128 m) = pad1024 (bitsOfBytesMsb m) h := by
  obtain ⟨k, hk, hk', e⟩ := pad1024_eq (bitsOfBytesMsb m) h
  rw [length_bitsOfBytesMsb] at hk
  rw [e, show k = 7 + 8 * ((239 - m.length % 128) % 128) by omega, ← List.replicate_append_replicate]
  simp only [pad128, bitsOfBytesMsb_append, bits_zeros, bitsOfBytesMsb_bytesBE, length_bitsOfBytesMsb, List.append_assoc,
    show bitsOfBytesMsb [0x80] = [1] ++ .replicate 7 0 by decide +kernel]
  rfl

/-- Block `i` of `P`. -/
def block128 (P : Bytes) (i : Nat) : Block 64 :=
  .ofFn fun j => .ofNat _ (natOfBytesBE ((P.drop (128 * i + 8 * j)).take 8))

/-- The final hash value from the initial one. -/
def hash128 (H0 : Vector (Word 64) 8) (m : Bytes) : Vector (Word 64) 8 :=
  (List.range ((pad128 m).length / 128)).foldl (fun H i => SHA512.processBlock H (block128 (pad128 m) i)) H0

theorem hash128_eq (H0) (m : Bytes) (h) :
    SHA512.hashComputation H0 (parse1024 (pad1024 (bitsOfBytesMsb m) h)) = hash128 H0 m := by
  rw [SHA512.hashComputation_eq, hash128, ← bits_pad128, ← List.foldl_map (f := block128 _)]
  congr 1
  refine List.ext_getElem (by simp; omega) fun i hi _ => Vector.ext fun j hj => ?_
  rw [Vector.getElem_toList, getElem_parse1024, List.getElem_map, List.getElem_range, block128, Vector.getElem_ofFn,
    ← natOfBitsMsb_bitsOfBytesMsb, bitsOfBytesMsb_take, bitsOfBytesMsb_drop]
  congr 4; dsimp only; omega

theorem schedule128_eq (M : Block 64) (W : Nat → Word 64) (first : ∀ t (h : t < 16), W t = M[t])
    (next : ∀ t, 16 ≤ t → t < 80 → W t = SHA512.σ1 (W (t - 2)) + W (t - 7) + SHA512.σ0 (W (t - 15)) + W (t - 16))
    (t : Nat) (h : t < 80) : (SHA512.schedule M 80)[t] = W t := by
  induction t using Nat.strongRecOn with | ind t ih => ?_
  rw [SHA512.getElem_schedule M h]
  split
  · rw [first]
  · rw [next t (by omega) h, ih _ (by omega), ih _ (by omega), ih _ (by omega), ih _ (by omega)]

theorem SHA512_eq (m : Bytes) (h) : (SHA512.bytes m h).toList = bytes (n := 8) (hash128 SHA512.H0 m).toList := by
  refine bitsOfBytesMsb_inj ((bitsOfBytesMsb_bytesOfBitsMsb (n := 64) _).trans ?_)
  rw [bits_bytes, toList_eight, ← hash128_eq]
  exact toList_append8 ..

theorem SHA384_eq (m : Bytes) (h) :
    (SHA384.bytes m h).toList = (bytes (n := 8) (hash128 SHA384.H0 m).toList).take 48 := by
  refine bitsOfBytesMsb_inj ((bitsOfBytesMsb_bytesOfBitsMsb (n := 48) _).trans ?_)
  rw [bitsOfBytesMsb_take, bits_bytes, toList_eight, ← hash128_eq]
  · exact (toList_append6 ..).trans (by simp [List.take_append, List.take_of_length_le])
  · have : m.length < 2 ^ 125 := h
    rw [length_bitsOfBytesMsb]; omega

end Agree.Sha2
