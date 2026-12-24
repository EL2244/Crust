import Standards.Rfc8439.Lemmas
import VerifiedGarbage.Spec.ChaCha20Poly1305

/-! RFC 8439. The outside functions take keys and nonces as lists, and the theorems speak of the lengths in the text.
Whole algorithms are compared in the words of the text, and by the last theorem in its pseudocode. The outside
functions on memory have no counterpart in the text. -/
namespace Agree.Rfc8439
open Standards Standards.Rfc8439 Standards.Rfc8439.Pseudocode
open VG.Spec
variable (key : Vector Byte 32) (counter : Word) (nonce : Vector Byte 12)

/-! ## ChaCha20 -/

/-- All words. -/
theorem quarterRound (a b c d : Word) : ChaCha20.quarterRound a b c d = quarterRound a b c d := rfl

/-- Every state and four different indices. The outside function also takes repeated indices. -/
theorem qround (s : State) (x y z w : Fin 16) (h) : ChaCha20.qround s x y z w = QUARTERROUND s x y z w h := rfl

theorem constants : ChaCha20.constants = Standards.Rfc8439.constants := rfl

/-- Every state. -/
theorem innerBlock (s : State) :
    ChaCha20.innerBlock s = diagonalRound (columnRound s) ∧ ChaCha20.innerBlock s = inner_block s :=
  and_self_iff.2 (by simp only [ChaCha20.innerBlock, diagonalRound, columnRound, ← qround])

/-- Every state. The right side is the form of `blockFunction_eq`. -/
theorem block (s : State) : ChaCha20.block s = s + Nat.repeat (diagonalRound ∘ columnRound) 10 s := by
  rw [ChaCha20.block, show ChaCha20.innerBlock = diagonalRound ∘ columnRound from funext fun s => (innerBlock s).1]
  generalize Nat.repeat _ 10 s = t
  exact Vector.ext fun i _ => by simp only [Vector.getElem_zipWith, Vector.getElem_add]; exact BitVec.add_comm ..

private theorem toList_flatten {α : Type} {m n : Nat} (X : Vector (Vector α n) m) :
    X.flatten.toList = X.toList.flatMap (·.toList) := by
  cases X; simp [Vector.flatten_mk, List.flatMap_def]; rfl

/-- Every state. -/
theorem serialize (s : State) : ChaCha20.serialize s = (serialize s).toList := by
  rw [Standards.Rfc8439.serialize, toList_flatten, Vector.toList_map, List.flatMap_map]; rfl

/-- Every word that lies within the string. Beyond it, the outside function reads zero bytes. -/
theorem wordLE {n : Nat} (x : Vector Byte (4 * n)) (j : Nat) (h : j < n) : ChaCha20.wordLE x.toList j = (words x)[j] := by
  have get (i : Nat) (hi : i < 4 * n) : x.toList.getD i 0 = x[i] := by simp [hi]
  have : (x.toList.drop (4 * j)).take 4 = [x[4 * j], x[4 * j + 1], x[4 * j + 2], x[4 * j + 3]] :=
    List.ext_getElem (by simp; omega) fun i _ hi => by
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp
  rw [ChaCha20.wordLE, get _ (by omega), get _ (by omega), get _ (by omega), get _ (by omega), words, Vector.getElem_ofFn,
    toList_block, this]
  generalize x[4 * j] = a, x[4 * j + 1] = b, x[4 * j + 2] = c, x[4 * j + 3] = d
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [natOfBytesLE, List.foldr, BitVec.toNat_append, BitVec.toNat_ofNat]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), ← Nat.shiftLeft_add_eq_or_of_lt (by omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
  omega

/-- Every key, counter and nonce, as in all that follows. -/
theorem initState : ChaCha20.initState key.toList counter nonce.toList = setup key counter nonce := by
  simp only [setup, ← wordLE (n := 8) key, ← wordLE (n := 3) nonce]; rfl

theorem chacha20Block :
    ChaCha20.chacha20Block key.toList counter nonce.toList = (blockFunction key counter nonce).toList := by
  rw [ChaCha20.chacha20Block, initState, serialize, blockFunction_eq, block]

private theorem blocks_eq (n : Nat) (h) :
    (List.range n).flatMap (fun j => ChaCha20.chacha20Block key.toList (counter + .ofNat 32 j) nonce.toList) =
      (keystream key counter nonce n h).toList := by
  rw [keystream, toList_flatten, List.flatMap_def, List.flatMap_def]
  refine congrArg _ (List.ext_getElem (by simp) fun j hj _ => ?_)
  simp only [List.getElem_map, List.getElem_range, Vector.getElem_toList, Vector.getElem_ofFn, chacha20Block]
  congr 2; apply BitVec.eq_of_toNat_eq; simp at *; omega

/-- Every message for which the block counter stays below `2^32`. Beyond that the outside counter wraps. -/
theorem encrypt (X : Bytes) (h) :
    ChaCha20.encrypt key.toList counter nonce.toList X = (ChaCha20 key counter nonce X h).toList := by
  rw [ChaCha20.encrypt, blocks_eq _ _ _ _ (by omega)]
  refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
  rw [List.getElem_zipWith, BitVec.xor_comm]
  simp only [ChaCha20, Vector.getElem_toList, Fips197.get_xor, getElem_first]; rfl

/-- The outside function takes the counter and the nonce as 16 bytes, and gives all the blocks up to the last counter. -/
theorem keystreamOf : ChaCha20.keystreamOf key.toList ((bytesLE (n := 4) counter).toList ++ nonce.toList) =
    (keystream key counter nonce (2 ^ 32 - counter.toNat)).toList := by
  have : ChaCha20.wordLE ((bytesLE (n := 4) counter).toList ++ nonce.toList) 0 = counter := by
    show counter.extractLsb' 24 8 ++ counter.extractLsb' 16 8 ++ counter.extractLsb' 8 8 ++ counter.extractLsb' 0 8 = counter
    iterate 3 rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by rfl)]
    exact BitVec.extractLsb'_eq_self
  rw [ChaCha20.keystreamOf, this, List.drop_left' (by simp), blocks_eq]

/-- That many bytes from the counter 1 on are `P_MAX`. -/
theorem length_keystreamOf :
    (ChaCha20.keystreamOf key.toList ((bytesLE (n := 4) 1).toList ++ nonce.toList)).length = P_MAX := by
  rw [keystreamOf, Vector.length_toList]; rfl

/-- The outside function starts from any state, here from those of `setup`. Every number of bytes for which the block
counter stays below `2^32`. -/
theorem keystream (n : Nat) (h) : ChaCha20.keystream (setup key counter nonce) n =
    (keystream key counter nonce (ceilDiv n 64) h).toList.take n := by
  rw [← blocks_eq]; simp only [ChaCha20.chacha20Block, initState]; rfl

/-! ## Poly1305 -/

/-- Every string. -/
theorem leNum (X : Bytes) : Poly1305.leNum X = natOfBytesLE X := by
  induction X with
  | nil => rfl
  | cons b X ih => rw [Poly1305.leNum, ih]; rfl

/-- Every length and number. -/
theorem leBytes (n x : Nat) : Poly1305.leBytes n x = (bytesLE (n := n) (.ofNat _ x)).toList := by
  refine List.ext_getElem (by simp [Poly1305.leBytes]) fun i _ hi => ?_
  simp only [Vector.length_toList] at hi
  simp only [Poly1305.leBytes, bytesLE, List.getElem_map, List.getElem_range, Vector.getElem_toList, Vector.getElem_ofFn]
  ext j hj
  simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, show 256 ^ i = 2 ^ (8 * i) from (Nat.pow_mul 2 8 i).symm,
    Nat.testBit_div_two_pow, hj, show j + 8 * i < 8 * n by omega, Nat.add_comm]

/-- Every number, and every string of 16 bytes. -/
theorem clamp : (∀ r, Poly1305.clamp r = clamp r) ∧
    ∀ r : Vector Byte 16, Poly1305.clamp (Poly1305.leNum r.toList) = natOfBytesLE (clamped r) :=
  ⟨fun _ => rfl, fun r => by rw [leNum, ← clamp_eq]; rfl⟩

theorem P : Poly1305.P = P := rfl

/-- Every message, as in the next two. -/
theorem blocks (m : Bytes) : (List.range (Poly1305.numBlocks m)).map (Poly1305.block m) = blocks m :=
  List.ext_getElem (by simp [length_blocks]; rfl) fun i _ _ => by simp [getElem_blocks, Poly1305.block]

/-- The right side is the loop of `Poly1305_eq`. -/
theorem accumulate (r : Nat) (m : Bytes) : Poly1305.accumulate r m = accumulate r (Standards.Rfc8439.blocks m) := by
  rw [← blocks, Standards.Rfc8439.accumulate, List.foldl_map, Poly1305.accumulate]
  congr 1; funext a i
  rw [leNum, natOfBytesLE_append, Nat.mul_comm]; simp [value, natOfBytesLE, P]

theorem mac (m : Bytes) : Poly1305.mac key.toList m = (Poly1305 key m).toList := by
  rw [Poly1305_eq, Poly1305.mac, leBytes, accumulate, leNum, leNum, List.take_of_length_le (l := List.drop ..) (by simp)]
  rfl

/-! ## The AEAD construction -/

theorem polyKeyGen : ChaCha20Poly1305.polyKeyGen key.toList nonce.toList = (oneTimeKey key nonce).toList := by
  rw [ChaCha20Poly1305.polyKeyGen, chacha20Block]; rfl

/-- Every string. -/
theorem pad16 (x : Bytes) : ChaCha20Poly1305.pad16 x = padding x.length ∧ ChaCha20Poly1305.pad16 x = pad16 x :=
  ⟨pad16_eq x, rfl⟩

/-- Lengths up to `A_MAX` and `P_MAX`, as in the next two. The outside functions check no lengths. -/
theorem macData (A C : Bytes) (h) : ChaCha20Poly1305.macData A C = macMessage A C h := by
  have : padding (A ++ padding A.length ++ C).length = padding C.length := by
    have := padding_spec A.length
    unfold padding at *; congr 1; simp at *; omega
  simp only [ChaCha20Poly1305.macData, macMessage, this, (pad16 _).1, leBytes, BitVec.ofNatLT_eq_ofNat]

theorem aeadEncrypt (P A : Bytes) (h) :
    let (C, T) := ChaCha20Poly1305.encrypt key.toList nonce.toList A P
    C ++ T = (Standards.Rfc8439.encrypt key nonce P A h).toList ∧ T.length = 16 := by
  simp only [ChaCha20Poly1305.encrypt, Standards.Rfc8439.encrypt, Vector.toList_append]
  rw [encrypt _ _ _ _ (by bound), polyKeyGen, macData _ _ (by bound), mac]; simp

/-- Every tag of 16 bytes. -/
theorem aeadDecrypt (A C : Bytes) (T : Vector Byte 16) (h) :
    ChaCha20Poly1305.decrypt key.toList nonce.toList A C T.toList = (decrypt key nonce A C T h).map (·.toList) := by
  rw [ChaCha20Poly1305.decrypt, decrypt, encrypt _ _ _ _ (by bound), polyKeyGen, macData _ _ h, mac]
  simp only [Vector.toList_inj]; split <;> rfl

/-- The outside function refuses a tag of another length. -/
theorem aeadDecrypt_none (K N A C T : Bytes) (h : T.length ≠ 16) : ChaCha20Poly1305.decrypt K N A C T = none :=
  if_no (fun e => h (by simp [← e, Poly1305.mac, Poly1305.leBytes])) ..

/-- The algorithm in the interface of RFC 5116, on all inputs that it admits. The last 16 bytes of the input `X` of
decryption are the tag. If `X` is shorter, all of it is, and both refuse. -/
theorem aead (N A X : Bytes) :
    (∀ h, let (C, T) := ChaCha20Poly1305.encrypt key.toList N A X
      C ++ T = (AEAD_CHACHA20_POLY1305.encrypt key N X A h).toList) ∧
    ∀ h, ChaCha20Poly1305.decrypt key.toList N A (X.take (X.length - 16)) (X.drop (X.length - 16)) =
      AEAD_CHACHA20_POLY1305.decrypt key N A X h := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨N, rfl⟩ : ∃ M : Vector Byte 12, N = M.toList :=
    ⟨first 12 N, (List.take_of_length_le h.2.1).symm⟩
  · have : first 12 N.toList = N := by ext; simp
    simp only [this]; exact (aeadEncrypt ..).1
  · have : first 12 N.toList = N := by ext; simp
    simp only [this]
    split
    · exact aeadDecrypt_none _ _ _ _ _ (by simp; omega)
    · refine .trans (congrArg _ (List.take_of_length_le (i := 16) (by simp; omega)).symm) ?_
      refine (aeadDecrypt key N A (first (X.length - 16) X) (first 16 (X.drop (X.length - 16))) (by bound)).trans ?_
      exact (bind_pure_comp (m := Option) ..).symm

/-- The pseudocode, on the same inputs. -/
theorem pseudocode (X A iv constant : Bytes) :
    ChaCha20.chacha20Block key.toList counter nonce.toList = (chacha20_block key counter nonce).toList ∧
    (∀ h, ChaCha20.encrypt key.toList counter nonce.toList X = (chacha20_encrypt key counter nonce X h).toList) ∧
    Poly1305.mac key.toList X = (poly1305_mac X key).toList ∧
    ChaCha20Poly1305.polyKeyGen key.toList nonce.toList = (poly1305_key_gen key nonce).toList ∧
    ∀ h, ChaCha20Poly1305.encrypt key.toList (constant ++ iv) A X =
      (chacha20_aead_encrypt A key iv constant X h).map (·.toList) (·.toList) := by
  rw [chacha20_block_eq, poly1305_mac_eq, poly1305_key_gen_eq]
  refine ⟨chacha20Block .., fun h => chacha20_encrypt_eq .. ▸ encrypt .., mac .., polyKeyGen .., fun h => ?_⟩
  have ⟨e, l⟩ := aeadEncrypt key (first 12 (constant ++ iv)) X A h.2
  rw [← chacha20_aead_encrypt_eq key A iv constant X h, toList_first, List.take_of_length_le (by simp; omega),
    Vector.toList_append] at e
  rw [toList_first, List.take_of_length_le (by simp; omega)] at l
  exact Prod.ext_iff.2 (List.append_inj' e (l.trans (by simp)))

end Agree.Rfc8439
