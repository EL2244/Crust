import Theorems.Rfc8439
import Theorems.Rfc8439Second.Mathematics

/-! The two texts of RFC 8439 agree. A word of the first is `BitVec.ofFin` of a word of the second. -/
namespace Standards.Rfc8439Second.Agree
open Mathematics Rfc8439.Pseudocode

def state {n : ℕ} (s : Vector Word n) : Vector Rfc8439.Word n := s.map .ofFin

theorem roll_eq (n : Fin 32) (x : Word) : BitVec.ofFin (roll n x) = (BitVec.ofFin (w := 32) x).rotateLeft n := by
  ext j hj
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofFin, testBit_roll _ _ _ hj, BitVec.getElem_rotateLeft]
  split <;> rw [BitVec.getElem_eq_testBit_toNat] <;> congr 1 <;> omega

theorem quarterRound (a b c d : Word) : let q := state (quarter #v[a, b, c, d])
    (q[0], q[1], q[2], q[3]) = Rfc8439.quarterRound (.ofFin a) (.ofFin b) (.ofFin c) (.ofFin d) := by
  have xor (x y : Word) : BitVec.ofFin (xor x y) = BitVec.ofFin (w := 32) x ^^^ .ofFin y :=
    BitVec.eq_of_toNat_eq (by simp [Rfc8439Second.xor])
  have add (x y : Word) : BitVec.ofFin (x + y) = BitVec.ofFin (w := 32) x + .ofFin y := rfl
  simp only [state, Vector.getElem_map, quarter, List.foldl, line, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ, roll_eq, xor, add]
  rfl

attribute [local irreducible] quarter Rfc8439.quarterRound

theorem QUARTERROUND (x y z w : Fin 16) (s : State) (h) :
    state (QUARTERROUND #v[x, y, z, w] s h) = Rfc8439.QUARTERROUND (state s) x y z w h := by
  have := quarterRound s[x] s[y] s[z] s[w]
  simp only [state, Vector.getElem_map, Fin.getElem_fin] at this
  simp only [QUARTERROUND_eq, Rfc8439.QUARTERROUND, state, Vector.map_set, Fin.getElem_fin, Vector.getElem_map, ← this]

theorem round (s : State) :
    state (round 0 s) = Rfc8439.columnRound (state s) ∧ state (round 1 s) = Rfc8439.diagonalRound (state s) := by
  rw [(round_eq _).2, (round_eq _).1]; simp only [QUARTERROUND]; exact ⟨rfl, rfl⟩

theorem inner_block (s : State) : state (Rfc8439Second.round 1 (Rfc8439Second.round 0 s)) = inner_block (state s) := by
  rw [(round _).2, (round _).1, Rfc8439.inner_block_eq]

theorem words {n : ℕ} (x : Vector Byte (4 * n)) :
    state (.ofFn fun i : Fin n => digit (2 ^ 32) (natOfBytesLE x) i) = Rfc8439.words x := by
  ext1 i hi
  exact BitVec.eq_of_toNat_eq (by rw [Rfc8439.val_words, ← digit_natOfBytesLE 4]; simp [state])

theorem serialize (s : State) : octets 64 (number s) = Rfc8439.serialize (state s) := by
  have : state (.ofFn fun i : Fin 16 => digit (2 ^ 32) (natOfBytesLE (Rfc8439.serialize (state s))) i) = state s :=
    (words (n := 16) _).trans (Rfc8439.words_serialize _)
  ext i hi j hj
  have bit := congrArg (fun v => v[i / 4].toNat.testBit (8 * (i % 4) + j)) this
  have digit := congrArg (·.val.testBit (8 * (i % 4) + j)) (digit_number s ⟨i / 4, by omega⟩)
  simp only [state, Vector.getElem_map, Vector.getElem_ofFn, BitVec.toNat_ofFin, testBit_digit, testBit_natOfBytesLE,
    Fin.getElem_fin, show 32 * (i / 4) + (8 * (i % 4) + j) = 8 * i + j by omega, show (8 * i + j) / 8 = i by omega,
    show (8 * i + j) % 8 = j by omega] at bit digit
  rw [octets, Vector.getElem_ofFn, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofFin, testBit_digit]
  simpa [hi, hj, show 8 * (i % 4) + j < 32 by omega, state] using digit.trans bit.symm

variable (key : Key) (counter : Word) (nonce : Nonce)

theorem constants : state constants = Rfc8439.constants := by decide +kernel

theorem setup : state (initial key counter nonce) = Rfc8439.setup key (.ofFin counter) nonce := by
  have := Rfc8439.natOfBytesLE_lt key; have := Rfc8439.natOfBytesLE_lt nonce; have := counter.isLt
  have : number Rfc8439Second.constants = 0x6b20657479622d323320646e61707865 := by decide +kernel
  simp only [Rfc8439.setup, Rfc8439.constants, ← words, Vector.length_toList, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ] at *
  ext1 i hi
  apply BitVec.eq_of_toNat_eq
  interval_cases i <;> simp [state, initial, val_digit] <;> omega

theorem blockFunction : block key counter nonce = Rfc8439.blockFunction key (.ofFin counter) nonce := by
  have (s : State) : state (rounds s) = Nat.repeat (Rfc8439.diagonalRound ∘ Rfc8439.columnRound) 10 (state s) := by
    rw [rounds_eq]; exact (Function.Semiconj.iterate_right inner_block 10).eq s
  rw [Rfc8439.blockFunction_eq, block, serialize, ← setup, ← this]
  congr 1; ext1 i hi; simp [state, final, add_comm]

theorem chacha20_block : block key counter nonce = chacha20_block key (.ofFin counter) nonce :=
  (blockFunction ..).trans (Rfc8439.chacha20_block_eq ..).symm

theorem keystream (n h) (i : ℕ) (hi : i < n * 64) :
    keystream key nonce ⟨64 * counter.val + i, by simp at h; omega⟩ =
      (Rfc8439.keystream key (.ofFin counter) nonce n h)[i] := by
  simp [Rfc8439Second.keystream, Rfc8439.keystream, blockFunction, Nat.mul_add_div, BitVec.ofNatLT]

/-- The preconditions are the same. -/
theorem ChaCha20 (X : Bytes) (h : Rfc8439.Fits (.ofFin counter) X.length) :
    chacha20 key counter nonce (first X.length X) h = Rfc8439.ChaCha20 key (.ofFin counter) nonce X h ∧
    chacha20 key counter nonce (first X.length X) h = chacha20_encrypt key (.ofFin counter) nonce X h := by
  rw [Rfc8439.chacha20_encrypt_eq, and_self]
  ext1 i hi
  rw [Rfc8439.ChaCha20, getElem_xor_bytes, getElem_first, Vector.getElem_toList, ← keystream, BitVec.xor_comm]
  exact Vector.getElem_ofFn ..

theorem clamp (r : Vector Byte 16) :
    number (Rfc8439Second.clamp (r.map (·.toFin))) = Rfc8439.Pseudocode.clamp (natOfBytesLE r) := by
  have octet : ∀ (a : Fin 16) (b : Fin 256) (j : Fin 8),
      (if a ∈ [3, 7, 11, 15] then b.val % 16 else if a ∈ [4, 8, 12] then 4 * (b.val / 4) else b.val).testBit j =
        (b.val.testBit j && Nat.testBit 0x0ffffffc0ffffffc0ffffffc0fffffff (8 * a + j)) := by decide +kernel
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Rfc8439.Pseudocode.clamp, Nat.testBit_and]
  by_cases h : i < 128
  · have := octet ⟨i / 8, by omega⟩ r[i / 8].toFin ⟨i % 8, by omega⟩
    have digit := (testBit_digit 8 _ (i / 8) (i % 8)).symm.trans (congrArg (·.val.testBit (i % 8))
      (digit_number (Rfc8439Second.clamp (r.map (·.toFin))) ⟨i / 8, by omega⟩))
    simp only [Nat.div_add_mod, Rfc8439Second.clamp, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map,
      apply_ite Fin.val] at digit this
    rw [this] at digit
    simpa [testBit_natOfBytesLE, Nat.mod_lt, show i / 8 < 16 by omega, Rfc8439Second.clamp,
      BitVec.getElem_eq_testBit_toNat] using digit
  · have {x : ℕ} (hx : x < 2 ^ 128) := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 h)))
    rw [this (number_eq _ ▸ Fin.isLt _), this (x := 0x0ffffffc0ffffffc0ffffffc0fffffff) (by decide), Bool.and_false]

theorem clamped (r : Vector Byte 16) :
    number (Rfc8439Second.clamp (r.map (·.toFin))) = natOfBytesLE (Rfc8439.clamped r) :=
  (clamp r).trans (Rfc8439.clamp_eq r)

theorem P : P = Rfc8439.P := rfl

theorem blocks (m : Bytes) (i : ℕ) (h) : coefficient m i = Rfc8439.value ((Rfc8439.blocks m)[i]'h) := by
  rw [coefficient_eq, Rfc8439.getElem_blocks, Rfc8439.natOfBytesLE_append, Rfc8439.value]; simp [natOfBytesLE]

theorem Poly1305 (m : Bytes) : poly1305 (.ofOctets key) m = Rfc8439.Poly1305 key m ∧
    poly1305 (.ofOctets key) m = poly1305_mac m key := by
  have r : (OneTimeKey.ofOctets key).r = Rfc8439.r key := by
    rw [Rfc8439.r, ← toList_first 16 _ (by simp), ← clamp]
    exact congrArg (number <| Rfc8439Second.clamp ·) (by ext1; simp)
  have s : (OneTimeKey.ofOctets key).s = Rfc8439.s key := by
    have := Rfc8439.natOfBytesLE_append (key.toList.take 16) (key.toList.drop 16)
    have := Rfc8439.natOfBytesLE_lt (key.toList.take 16)
    simp [OneTimeKey.ofOctets, Rfc8439.s] at *; omega
  rw [Rfc8439.poly1305_mac_eq, and_self, Rfc8439.Poly1305_eq, Rfc8439.accumulate_eq_sum, poly1305, octets_eq, r, s,
    accumulator, ← Fin.sum_univ_def, ← Rfc8439.length_blocks]
  refine congrArg (fun f : Fin _ → ℕ => bytesLE (n := 16) (.ofNat 128 ((∑ i, f i) % _ + _))) (funext fun i => ?_)
  rw [blocks m i i.isLt, Fin.val_rev, Nat.sub_add_eq, Nat.sub_add_cancel (by omega)]; rfl

theorem extendNonce : widen = Rfc8439.extendNonce := rfl

theorem oneTimeKey :
    oneTimeKey key nonce = Rfc8439.oneTimeKey key nonce ∧ oneTimeKey key nonce = poly1305_key_gen key nonce := by
  rw [Rfc8439.poly1305_key_gen_eq, and_self]
  ext1 i hi
  rw [Rfc8439.oneTimeKey, getElem_first, Vector.getElem_toList, Rfc8439Second.oneTimeKey, Vector.getElem_ofFn]
  simp only [Rfc8439Second.keystream, blockFunction, show i / 64 = 0 by omega, show i % 64 = i by omega]; rfl

theorem padding (X : Bytes) : padded X = X ++ Rfc8439.padding X.length ∧ padded X = X ++ pad16 X :=
  ⟨rfl, Rfc8439.pad16_eq X ▸ rfl⟩

theorem macMessage (A C : Bytes) (h) : authenticated A C = Rfc8439.macMessage A C h := by
  have : Rfc8439.padding (A ++ (Rfc8439.padding A.length ++ C)).length = Rfc8439.padding C.length := by
    have := Rfc8439.padding_spec A.length
    unfold Rfc8439.padding at *; congr 1; simp at *; omega
  simp only [authenticated, Rfc8439.macMessage, this, (padding _).1, octets_eq, List.append_assoc,
    BitVec.ofNatLT_eq_ofNat]

theorem originalBlock (counter : Fin (2 ^ 64)) (nonce) :
    originalBlock key counter nonce = Rfc8439.originalBlock key (.ofFin counter) nonce := by
  rw [Rfc8439Second.originalBlock, blockFunction, octets_eq, Rfc8439.originalBlock]
  have (i : ℕ) : BitVec.ofFin (digit (2 ^ 32) counter i) = (BitVec.ofFin (w := 64) counter).extractLsb' (32 * i) 32 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofFin, val_digit, ← pow_mul]; simp [Nat.shiftRight_eq_div_pow])
  rw [this, ← this 1, show BitVec.ofNat (8 * 4) _ = .ofFin (digit (2 ^ 32) counter 1) from BitVec.ofNat_toNat ..]

theorem encrypt (c : Context) (X : Text P_MAX) : c.seal X = Rfc8439.encrypt c.key c.nonce X c.aad ⟨X.2, c.aad.2⟩ := by
  have : (c.cipher X).val = Rfc8439.ChaCha20 c.key 1 c.nonce X (by have := X.2; simp [P_MAX] at *; omega) :=
    congrArg Vector.toList (ChaCha20 c.key 1 c.nonce X _).1
  simp only [Context.seal, Context.tag, Rfc8439.encrypt, Vector.toList_append, this, (Poly1305 ..).1, (oneTimeKey ..).1]
  rw [macMessage]

theorem chacha20_aead_encrypt (A : Text A_MAX) (sender : Vector Byte 4) (iv : Vector Byte 8) (X : Text P_MAX) :
    let C := chacha20_aead_encrypt A key iv sender X ⟨by simp, X.2, A.2⟩
    Context.seal ⟨key, widen sender iv, A⟩ X = C.1 ++ C.2 := by
  have := Rfc8439.chacha20_aead_encrypt_eq key A iv sender X ⟨by simp, X.2, A.2⟩
  have nonce (X : Nonce) (h) : first 12 X.toList h = X := by ext1; simp
  simp only [← Vector.toList_append, nonce] at this ⊢
  rw [this, encrypt]; rfl

/-- The first text takes the ciphertext and the tag apart, and has one refusal. -/
theorem decrypt (c : Context) (C : Text P_MAX) (T : Vector Byte 16) : c.unseal (C.val ++ T) =
    (Rfc8439.decrypt c.key c.nonce c.aad C T ⟨c.aad.2, C.2⟩).elim (.error .notAuthentic)
      fun X => .ok ⟨X, by simpa using C.2⟩ := by
  have := C.2
  have e (h) : (first ((C.val ++ T.toList).length - 16) (C.val ++ T.toList) h).toList = C := by simp
  rw [Context.unseal, dif_no (by simp), dif_no (by simp; omega), Rfc8439.decrypt]
  simp only [e, Subtype.coe_eta, List.append_cancel_left_eq, Vector.toList_inj, Context.tag, (Poly1305 ..).1,
    (oneTimeKey ..).1, macMessage _ _ ⟨c.aad.2, C.2⟩]
  split
  · exact congrArg Except.ok (Subtype.ext (congrArg Vector.toList (ChaCha20 c.key 1 c.nonce C _).1))
  · rfl

attribute [local irreducible] Context.seal Context.unseal Rfc8439.encrypt Rfc8439.decrypt in
theorem AEAD_CHACHA20_POLY1305 : AEAD_CHACHA20_POLY1305 = Rfc8439.AEAD_CHACHA20_POLY1305 := by
  unfold Rfc8439Second.AEAD_CHACHA20_POLY1305 Rfc8439.AEAD_CHACHA20_POLY1305
  congr 1
  · funext K N X A h
    exact Vector.toList_inj.1 ((List.take_of_length_le (by simp [Context.seal, Context.cipher])).trans (encrypt ..))
  · funext K N A C h
    refine Option.ext fun X => .trans ?_ (Rfc8439.decrypt_eq_some K N A C X h).symm
    constructor
    · intro e
      obtain ⟨X, some, rfl⟩ := Option.map_eq_some_iff.1 e
      have (r : Except Refusal (Text P_MAX)) (e : r.toOption = .some X) : r = .ok X := by cases r <;> cases e; rfl
      have := this _ some
      exact ⟨⟨h.1, h.2.1, X.2, h.2.2.1⟩, ((unseal_iff ..).1 this).symm.trans (encrypt ..)⟩
    · rintro ⟨h', e⟩
      rw [(unseal_iff _ _ ⟨X, h'.2.2.1⟩).2 ((encrypt ..).trans e.symm)]; rfl

theorem concatenated : joined = Rfc8439.concatenated := rfl

theorem registry (n : ℕ) : Rfc8439.registry n = if n = entry.1 then some entry.2 else none := by
  unfold Rfc8439.registry; split <;> simp_all [entry, AEAD_CHACHA20_POLY1305]

end Standards.Rfc8439Second.Agree
