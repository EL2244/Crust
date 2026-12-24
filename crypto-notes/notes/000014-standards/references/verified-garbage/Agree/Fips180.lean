import Standards.Fips180.Fast
import VerifiedGarbage.Spec.Sha1
import VerifiedGarbage.Spec.Sha256
import VerifiedGarbage.Spec.Sha512

/-! FIPS 180-4. The outside functions take bytes, and reduce the length of a message that is too long. -/
namespace Agree.Fips180
open Standards Standards.Fips180 VG.Spec

theorem range_eq (n : Nat) : List.range n = (List.finRange n).map Fin.val := List.ext_getElem (by simp) (by simp)

theorem getElem!_reverse {w t : Nat} (W : Vector (Word w) t) (i : Nat) (h : i < t) :
    W.toList.reverse[i]! = W[t - (i + 1)] := by
  simp [h, Nat.sub_sub, Nat.add_comm]

theorem take_drop (P : Bytes) (k n : Nat) (h : k + n ≤ P.length) :
    (P.drop k).take n = (List.range n).map fun i => P.getD (k + i) 0 :=
  List.ext_getElem (by simp; omega) fun i hi _ => by simp at hi; simp [show k + i < P.length by omega]

theorem bytesBE_eq {n : Nat} (x : BitVec (8 * n)) :
    ((List.range n).reverse.map fun i => x.extractLsb' (8 * i) 8) = (bytesBE x).toList :=
  List.ext_getElem (by simp) (by simp [bytesBE, bytesLE])

theorem toList_append4 (a b c d : Byte) :
    (bitsMsb (a ++ b ++ c ++ d)).toList = bitsOfBytesMsb [a, b, c, d] := by
  simp only [bitsMsb_append, Vector.toList_append]; simp [bitsOfBytesMsb_cons]
theorem toList_append8 (a b c d e f g h : Byte) :
    (bitsMsb (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h)).toList = bitsOfBytesMsb [a, b, c, d, e, f, g, h] := by
  simp only [bitsMsb_append, Vector.toList_append]; simp [bitsOfBytesMsb_cons]

/-! ## Padding and parsing, which the file on SHA-1 repeats -/

/-- Every message of bytes that the standard admits. -/
theorem sha256_pad (m : Bytes) (h) : bitsOfBytesMsb (Sha256.pad m) = pad512 (bitsOfBytesMsb m) h := by
  obtain ⟨k, hk, hk', e⟩ := pad512_eq _ h
  obtain rfl : k = 7 + 8 * ((119 - m.length % 64) % 64) := by simp at hk; omega
  rw [e, ← List.replicate_append_replicate, Sha256.pad, bytesBE_eq (n := 8)]
  simp only [bitsOfBytesMsb_append, bitsOfBytesMsb_bytesBE, Fast.bitsOfBytesMsb_zeros, length_bitsOfBytesMsb,
    show bitsOfBytesMsb [0x80] = [1] ++ .replicate 7 0 by decide +kernel, List.append_assoc]

/-- Every string of bytes. -/
theorem sha256_parse (P : Bytes) : ((List.range (P.length / 64)).map fun i =>
    Vector.ofFn (Sha256.parseBlock fun k => P.getD (64 * i + k) 0)) = (parse512 (bitsOfBytesMsb P)).toList := by
  refine List.ext_getElem (by simp; omega) fun i hi _ => Vector.ext fun j hj => ?_
  have : 64 * i + 4 * j + 4 ≤ P.length := by simp at hi; omega
  rw [Vector.getElem_toList, getElem_parse512, show 32 * (16 * i + j) = 8 * (64 * i + 4 * j) by omega,
    ← bitsOfBytesMsb_drop, ← bitsOfBytesMsb_take _ 4, take_drop _ _ _ this]
  refine (word_bitsMsb _).symm.trans (congrArg (BitVec.ofNat 32 <| natOfBitsMsb ·) ?_)
  simp only [List.getElem_map, Vector.getElem_ofFn, Sha256.parseBlock]
  refine (toList_append4 ..).trans ?_
  simp [List.range_succ, bitsOfBytesMsb_cons, Nat.add_assoc]

/-- Every message of bytes that the standard admits. -/
theorem sha512_pad (m : Bytes) (h) : bitsOfBytesMsb (Sha512.pad m) = pad1024 (bitsOfBytesMsb m) h := by
  obtain ⟨k, hk, hk', e⟩ := pad1024_eq _ h
  obtain rfl : k = 7 + 8 * ((239 - m.length % 128) % 128) := by simp at hk; omega
  rw [e, ← List.replicate_append_replicate, Sha512.pad, bytesBE_eq (n := 16)]
  simp only [bitsOfBytesMsb_append, bitsOfBytesMsb_bytesBE, Fast.bitsOfBytesMsb_zeros, length_bitsOfBytesMsb,
    show bitsOfBytesMsb [0x80] = [1] ++ .replicate 7 0 by decide +kernel, List.append_assoc]

/-- Every string of bytes. -/
theorem sha512_parse (P : Bytes) : ((List.range (P.length / 128)).map fun i =>
    Vector.ofFn (Sha512.parseBlock fun k => P.getD (128 * i + k) 0)) = (parse1024 (bitsOfBytesMsb P)).toList := by
  refine List.ext_getElem (by simp; omega) fun i hi _ => Vector.ext fun j hj => ?_
  have : 128 * i + 8 * j + 8 ≤ P.length := by simp at hi; omega
  rw [Vector.getElem_toList, getElem_parse1024, show 64 * (16 * i + j) = 8 * (128 * i + 8 * j) by omega,
    ← bitsOfBytesMsb_drop, ← bitsOfBytesMsb_take _ 8, take_drop _ _ _ this]
  refine (word_bitsMsb _).symm.trans (congrArg (BitVec.ofNat 64 <| natOfBitsMsb ·) ?_)
  simp only [List.getElem_map, Vector.getElem_ofFn, Sha512.parseBlock]
  refine (toList_append8 ..).trans ?_
  simp [List.range_succ, bitsOfBytesMsb_cons, Nat.add_assoc]

/-! ## Hash computation -/

theorem sha1_schedule (M : Fin 16 → Word 32) (t : Nat) :
    Sha1.schedule M t = (SHA1.schedule (.ofFn M) t).toList.reverse := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Sha1.schedule, SHA1.schedule, ih, Vector.toList_push, List.reverse_append, List.reverse_singleton,
      List.singleton_append, show t < 16 ↔ t ≤ 15 by omega, Vector.getElem_ofFn]
    split
    · rfl
    · simp (disch := omega) only [getElem!_reverse, ROTL_eq_rotateLeft]

theorem sha1_W (M : Fin 16 → Word 32) (t : Fin 80) : Sha1.W M t = (SHA1.schedule (.ofFn M) 80)[t] := by
  rw [Sha1.W, sha1_schedule, Fin.getElem_fin, SHA1.getElem_schedule_of_lt]; simp [List.getLast?_eq_getElem?]

theorem sha1_f (t : Fin 80) (x y z : Word 32) : Sha1.f t x y z = SHA1.f t x y z := by
  simp only [Sha1.f, SHA1.f, ← Nat.lt_succ_iff]; rfl

theorem sha1_K : ∀ t : Fin 80, Sha1.K t = SHA1.K t := by decide +kernel

/-- Every hash value and block. -/
theorem sha1_compress (H : Vector (Word 32) 5) (M : Fin 16 → Word 32) :
    Sha1.compress H M = SHA1.processBlock H (.ofFn M) := by
  let vec (s : Word 32 × Word 32 × Word 32 × Word 32 × Word 32) :=
    #v[s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2]
  have e : H = vec (H[0], H[1], H[2], H[3], H[4]) := Vector.toList_inj.1 (Fast.toList5 H)
  have := List.foldl_hom vec
    (g₁ := fun s (t : Fin 80) => SHA1.round t (SHA1.schedule (.ofFn M) 80)[t] s)
    (g₂ := fun v t => Sha1.round M v t) (l := List.finRange 80)
    (init := (H[0], H[1], H[2], H[3], H[4]))
    fun s t => by simp only [← sha1_W, ← sha1_K, SHA1.round, ← sha1_f, ROTL_eq_rotateLeft]; rfl
  rw [← e] at this
  rw [SHA1.processBlock_eq, Sha1.compress, Sha1.rounds, range_eq, List.foldl_map, this]
  generalize List.foldl _ _ _ = s
  conv => lhs; rw [e]
  simp [vec]

/-- Every hash value and string of bytes. -/
theorem sha1_compressList (H : Vector (Word 32) 5) (P : Bytes) :
    Sha1.compressList H P (P.length / 64) = SHA1.hashComputation H (parse512 (bitsOfBytesMsb P)) := by
  rw [SHA1.hashComputation_eq, ← sha256_parse, List.foldl_map, Sha1.compressList]; simp only [sha1_compress]; rfl

theorem sha256_schedule (M : Fin 16 → Word 32) (t : Nat) :
    Sha256.schedule M t = (SHA256.schedule (.ofFn M) t).toList.reverse := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Sha256.schedule, SHA256.schedule, ih, Vector.toList_push, List.reverse_append, List.reverse_singleton,
      List.singleton_append, show t < 16 ↔ t ≤ 15 by omega, Vector.getElem_ofFn]
    split
    · rfl
    · simp (disch := omega) only [getElem!_reverse]; rfl

theorem sha256_W (M : Fin 16 → Word 32) (t : Fin 64) : Sha256.W M t = (SHA256.schedule (.ofFn M) 64)[t] := by
  rw [Sha256.W, sha256_schedule, Fin.getElem_fin, SHA256.getElem_schedule_of_lt]; simp [List.getLast?_eq_getElem?]

theorem sha256_K : ∀ t : Fin 64, Sha256.K t = SHA256.K[t] := by decide +kernel

/-- Every hash value and block. -/
theorem sha256_compress (H : Vector (Word 32) 8) (M : Fin 16 → Word 32) :
    Sha256.compress H M = SHA256.processBlock H (.ofFn M) := by
  let vec (s : Word 32 × Word 32 × Word 32 × Word 32 × Word 32 × Word 32 × Word 32 × Word 32) :=
    #v[s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2]
  have e : H = vec (H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]) := Vector.toList_inj.1 (Fast.toList8 H)
  have := List.foldl_hom vec
    (g₁ := fun s (t : Fin 64) => SHA256.round SHA256.K[t] (SHA256.schedule (.ofFn M) 64)[t] s)
    (g₂ := fun v t => Sha256.round M v t) (l := List.finRange 64)
    (init := (H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]))
    fun s t => by simp only [← sha256_W, ← sha256_K]; rfl
  rw [← e] at this
  rw [SHA256.processBlock_eq, Sha256.compress, Sha256.rounds, range_eq, List.foldl_map, this]
  generalize List.foldl _ _ _ = s
  conv => lhs; rw [e]
  simp [vec]

/-- Every hash value and string of bytes. -/
theorem sha256_compressList (H : Vector (Word 32) 8) (P : Bytes) :
    Sha256.compressList H P (P.length / 64) = SHA256.hashComputation H (parse512 (bitsOfBytesMsb P)) := by
  rw [SHA256.hashComputation_eq, ← sha256_parse, List.foldl_map, Sha256.compressList]; simp only [sha256_compress]

theorem sha512_schedule (M : Fin 16 → Word 64) (t : Nat) :
    Sha512.schedule M t = (SHA512.schedule (.ofFn M) t).toList.reverse := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Sha512.schedule, SHA512.schedule, ih, Vector.toList_push, List.reverse_append, List.reverse_singleton,
      List.singleton_append, show t < 16 ↔ t ≤ 15 by omega, Vector.getElem_ofFn]
    split
    · rfl
    · simp (disch := omega) only [getElem!_reverse]; rfl

theorem sha512_W (M : Fin 16 → Word 64) (t : Fin 80) : Sha512.W M t = (SHA512.schedule (.ofFn M) 80)[t] := by
  rw [Sha512.W, sha512_schedule, Fin.getElem_fin, SHA512.getElem_schedule_of_lt]; simp [List.getLast?_eq_getElem?]

theorem sha512_K : ∀ t : Fin 80, Sha512.K t = SHA512.K[t] := by decide +kernel

/-- Every hash value and block. -/
theorem sha512_compress (H : Vector (Word 64) 8) (M : Fin 16 → Word 64) :
    Sha512.compress H M = SHA512.processBlock H (.ofFn M) := by
  let vec (s : Word 64 × Word 64 × Word 64 × Word 64 × Word 64 × Word 64 × Word 64 × Word 64) :=
    #v[s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2]
  have e : H = vec (H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]) := Vector.toList_inj.1 (Fast.toList8 H)
  have := List.foldl_hom vec
    (g₁ := fun s (t : Fin 80) => SHA512.round SHA512.K[t] (SHA512.schedule (.ofFn M) 80)[t] s)
    (g₂ := fun v t => Sha512.round M v t) (l := List.finRange 80)
    (init := (H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]))
    fun s t => by simp only [← sha512_W, ← sha512_K]; rfl
  rw [← e] at this
  rw [SHA512.processBlock_eq, Sha512.compress, Sha512.rounds, range_eq, List.foldl_map, this]
  generalize List.foldl _ _ _ = s
  conv => lhs; rw [e]
  simp [vec]

/-- Every hash value and string of bytes. -/
theorem sha512_compressList (H : Vector (Word 64) 8) (P : Bytes) :
    Sha512.compressList H P (P.length / 128) = SHA512.hashComputation H (parse1024 (bitsOfBytesMsb P)) := by
  rw [SHA512.hashComputation_eq, ← sha512_parse, List.foldl_map, Sha512.compressList]; simp only [sha512_compress]

/-! ## The hash functions, on every message of bytes that the standard admits -/

theorem hash_congr {H G : Hash} (e : H = G) (m h) : (H m h).toList = (G m (e ▸ h)).toList := by subst e; rfl

theorem digest32 {n : Nat} (H : Vector (Word 32) n) (L : Nat) (h) :
    (Fast.digest (k := 4) L H h).toList = (H.toList.flatMap Sha256.wordBytes).take L := by
  rw [show Sha256.wordBytes = _ from funext fun x => bytesBE_eq (n := 4) x]; rfl
theorem digest64 {n : Nat} (H : Vector (Word 64) n) (L : Nat) (h) :
    (Fast.digest (k := 8) L H h).toList = (H.toList.flatMap Sha512.wordBytes).take L := by
  rw [show Sha512.wordBytes = _ from funext fun x => bytesBE_eq (n := 8) x]; rfl

theorem final256 (H : Vector (Word 32) 8) (m : Bytes) (h : m.length < 2 ^ 61) : Sha256.finalHash H m =
    (Fast.digest (k := 4) 32 ((Fast.preprocess512 m).foldl Fast.SHA256.processBlock H)).toList := by
  rw [digest32, ← Fast.preprocess512_eq m (by simp; omega), ← Fast.SHA256.processBlock_eq,
    ← SHA256.hashComputation_eq, ← sha256_pad, ← sha256_compressList, List.take_of_length_le]
  · rfl
  · rw [Fast.toList8]; exact Nat.le_refl 32

theorem final512 (H : Vector (Word 64) 8) (m : Bytes) (h : m.length < 2 ^ 125) : Sha512.finalHash H m =
    (Fast.digest (k := 8) 64 ((Fast.preprocess1024 m).foldl Fast.SHA512.processBlock H)).toList := by
  rw [digest64, ← Fast.preprocess1024_eq m (by simp; omega), ← Fast.SHA512.processBlock_eq,
    ← SHA512.hashComputation_eq, ← sha512_pad, ← sha512_compressList, List.take_of_length_le]
  · rfl
  · rw [Fast.toList8]; exact Nat.le_refl 64

theorem sha1 (m : Bytes) (h : m.length < 2 ^ 61) : Sha1.hash m = (SHA1.bytes m h).toList := by
  rw [hash_congr Fast.SHA1.bytes_eq, show (Fast.SHA1.bytes m _).toList = _ from digest32 _ 20 (by decide),
    ← Fast.preprocess512_eq m (by simp; omega), ← Fast.SHA1.processBlock_eq, ← SHA1.hashComputation_eq,
    ← sha256_pad, ← sha1_compressList, List.take_of_length_le]
  · rfl
  · rw [Fast.toList5]; exact Nat.le_refl 20
theorem sha224 (m : Bytes) (h : m.length < 2 ^ 61) : Sha256.sha224 m = (SHA224.bytes m h).toList := by
  rw [hash_congr Fast.SHA224.bytes_eq, Sha256.sha224, final256 _ m h]; exact List.take_take ..
theorem sha256 (m : Bytes) (h : m.length < 2 ^ 61) : Sha256.hash m = (SHA256.bytes m h).toList := by
  rw [hash_congr Fast.SHA256.bytes_eq, Sha256.hash, final256 _ m h]; rfl
theorem sha384 (m : Bytes) (h : m.length < 2 ^ 125) : Sha512.sha384 m = (SHA384.bytes m h).toList := by
  rw [hash_congr Fast.SHA384.bytes_eq, Sha512.sha384, final512 _ m h]; exact List.take_take ..
theorem sha512 (m : Bytes) (h : m.length < 2 ^ 125) : Sha512.sha512 m = (SHA512.bytes m h).toList := by
  rw [hash_congr Fast.SHA512.bytes_eq, Sha512.sha512, final512 _ m h]; rfl
theorem sha512_224 (m : Bytes) (h : m.length < 2 ^ 125) : Sha512.sha512_224 m = (SHA512_224.bytes m h).toList := by
  rw [hash_congr Fast.SHA512_224.bytes_eq, Sha512.sha512_224, final512 _ m h]; exact List.take_take ..
theorem sha512_256 (m : Bytes) (h : m.length < 2 ^ 125) : Sha512.sha512_256 m = (SHA512_256.bytes m h).toList := by
  rw [hash_congr Fast.SHA512_256.bytes_eq, Sha512.sha512_256, final512 _ m h]; exact List.take_take ..

end Agree.Fips180
