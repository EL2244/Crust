import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Standards.Fips180.Fast
import Standards.Rfc10032.Kernel

/-! What RFC 10032 asserts of its primitives, of decryption, of the parallel modes, of streams, of MACs and of nonces. -/
namespace Standards.Rfc10032
variable (t : ℕ) [TagLength t] {D : ℕ} [Degree D]

/-! ## 2 Conventions and definitions -/

theorem LE64_spec (x h) : natOfBytesLE (bytesOfBitsMsb (n := 8) (LE64 x h)) = x := by
  have : (bytesOfBitsMsb (n := 8) (LE64 x h)).toList = bytesLE (n := 8) (BitVec.ofNatLT x h) :=
    bitsOfBytesMsb_inj (by rw [bitsOfBytesMsb_bytesOfBitsMsb]; simp [LE64, List.take_of_length_le])
  have e := natOfBitsMsb_bitsOfBytesMsb (bytesBE (n := 8) (BitVec.ofNatLT x h))
  rw [bitsOfBytesMsb_bytesBE] at e
  simpa [this, natOfBitsMsb, bitsMsb, natOfBitsLsb_bitsLsb, natOfBytesBE, bytesBE] using e.symm

theorem Byte_spec (x h) : natOfBitsMsb (Byte x h) = x := int_binary x 8 h

/-- The fewest zeros are appended that make the length a multiple of `n`. -/
theorem ZeroPad_spec (x : Bits) (n : ℕ) [NeZero n] :
    ∃ k < n, (ZeroPad x n).toList = x ++ (Zeros k).toList ∧ n ∣ x.length + k := by
  have := le_ceilDiv_mul x.length n
  have := Nat.div_mul_le_self (x.length + (n - 1)) n
  have := Nat.pos_of_neZero n
  refine ⟨ceilDiv x.length n * n - x.length, by unfold ceilDiv; omega, ?_, ceilDiv x.length n, ?_⟩
  · simp [ZeroPad, List.take_of_length_le, *]
  · rw [Nat.mul_comm n]; omega

theorem ZeroPad_multiple (x : Bits) (n : ℕ) [NeZero n] (h : n ∣ x.length) : (ZeroPad x n).toList = x := by
  obtain ⟨k, hk, e, d⟩ := ZeroPad_spec x n
  simp [e, Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right h).1 d) hk]

/-- The whole blocks and the rest make up the string. -/
theorem Split_Tail (x : Bits) (n : ℕ) :
    (Split x n).flatten.toList ++ (Tail x (x.length % n) (Nat.mod_le ..)).toList = x := by
  have := Nat.div_add_mod' x.length n
  refine List.ext_getElem (by simpa) fun i _ hi => ?_
  simp only [List.getElem_append, Vector.length_toList, Vector.getElem_toList]
  split
  · simp [Nat.div_add_mod, hi]
  · simp only [getElem_Tail]; congr 1; omega

theorem Tail_zero (x : Bits) : (Tail x 0).toList = [] := by simp

/-- The bytes of the constants are the first 32 Fibonacci numbers modulo 256. -/
theorem C0_C1 : (C0 ++ C1).toList = bitsOfBytesMsb ((List.range 32).map fun i => .ofNat 8 i.fib) := by decide +kernel

/-! ## 3 and 4, with 5.2, 5.3 and 6 -/

theorem limits_bits : 8 * P_MAX = 2 ^ 64 - 8 ∧ 8 * A_MAX = 2 ^ 64 - 8 ∧ 8 * C_MAX t = 2 ^ 64 - 8 + t := by
  rcases TagLength.cases (tag_len_bits := t) with rfl | rfl <;> decide

/-- The four families meet the hypothesis of the theorems below. -/
theorem lawful : AEGIS128L.Lawful ∧ AEGIS256.Lawful ∧ (AEGIS128X D).Lawful ∧ (AEGIS256X D).Lawful :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

section
variable (X : Variant) [X.Lawful]

/-- Decryption returns `msg` if `ct` and `tag` are its encryption, and only then. -/
theorem Decrypt_iff (ct tag ad key nonce h) (msg : Vector Bool (List.length ct)) :
    X.Decrypt t ct tag ad key nonce h = some msg ↔
      (X.Encrypt t msg ad key nonce (by simpa)).1.toList = ct ∧ (X.Encrypt t msg ad key nonce (by simpa)).2 = tag := by
  let E (m : Vector Bool ct.length) := X.Encrypt t m ad key nonce (by simpa)
  have back (m tag) (e : (E m).1.toList = ct) := X.Decrypt_of_Encrypt t e tag h
  -- Encryption is injective on strings of one length, and so every such string is a ciphertext.
  have : Finite (Vector Bool ct.length) :=
    .of_injective (fun v (i : Fin ct.length) => v[i]) fun _ _ e => Vector.ext fun i hi => congrFun e ⟨i, hi⟩
  have inj (a b) (e : (E a).1.toList = (E b).1.toList) : a = b := by
    have := (X.Decrypt_of_Encrypt t rfl (E a).2 (by simpa)).symm.trans (X.Decrypt_of_Encrypt t e.symm (E a).2 (by simpa))
    rw [if_yes rfl] at this
    split at this
    · simpa [Vector.toList_inj] using this
    · cases this
  obtain ⟨m, e⟩ := Finite.surjective_of_injective (f := fun m => (E m).1.cast (m := ct.length) (by simp))
    (fun a b e => inj a b (congrArg Vector.toList e :)) (first _ ct)
  have e : (E m).1.toList = ct := by simpa [Vector.toList_cast] using congrArg Vector.toList e
  constructor
  · intro d
    have := back m tag e
    rw [d] at this
    split at this <;> simp only [Option.map_some, Option.some.injEq, Vector.toList_inj, reduceCtorEq] at this
    subst this; exact ⟨e, Eq.symm ‹_›⟩
  · rintro ⟨e, rfl⟩
    have := back msg (E msg).2 e
    rw [if_yes rfl, Option.map_eq_some_iff] at this
    obtain ⟨_, d, e⟩ := this
    rw [d, Vector.toList_inj.1 e]

/-- The ciphertext does not depend on the length of the tag. -/
theorem ct_tagLength (t' : ℕ) [TagLength t'] (msg ad key nonce h) :
    (X.Encrypt t msg ad key nonce h).1 = (X.Encrypt t' msg ad key nonce h).1 := by simp only [X.Encrypt_eq]

/-- The bound on the combined string is the bound on `ct`. -/
theorem combined_le_iff (n : ℕ) : n + t ≤ 8 * C_MAX t ↔ n ≤ 8 * P_MAX := by have := limits_bits t; omega

omit [TagLength t] in
theorem toList_combined_ct {n : ℕ} (ct : Vector Bool n) (tag) (h : n + t ≤ 8 * C_MAX t) :
    (combined_ct t ct tag h).toList = ct.toList ++ tag.toList := Vector.toList_append

omit [X.Lawful] in
/-- On bytes, the ciphertext is `ct ‖ tag`. -/
theorem bits_encrypt (K N P A h) : bitsOfBytesMsb ((X.aead t).encrypt K N P A h) =
    let (ct, tag) := X.Encrypt t (bitsOfBytesMsb P) (bitsOfBytesMsb A) (first _ (bitsOfBytesMsb K))
      (first _ (bitsOfBytesMsb N)) (by simp at *; omega)
    ct.toList ++ tag.toList := by
  simp [bitsOfBytesMsb_bytesOfBitsMsb, Vector.toList_cast, combined_ct]

/-- On bytes, decryption returns `P` if `C` is its encryption, and only then. -/
theorem aead_decrypt_iff (K N A C h) (P : Bytes) :
    (X.aead t).decrypt K N A C h = some P ↔ ∃ h', C = (X.aead t).encrypt K N P A h' := by
  have := TagLength.cases (tag_len_bits := t)
  have h₀ : X.K_LEN ≤ N.length ∧ N.length ≤ X.K_LEN ∧ A.length ≤ A_MAX ∧ C.length ≤ P_MAX + t / 8 := h
  have bits (m : Vector Bool (8 * (C.length - t / 8))) := bitsOfBytesMsb_bytesOfBitsMsb m
  constructor
  · intro d
    simp only [Option.dite_none_left_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Decrypt_iff] at d
    obtain ⟨long, msg, ⟨e₁, e₂⟩, rfl⟩ := d
    refine ⟨by simp at *; omega, bitsOfBytesMsb_inj ?_⟩
    have congr {m m' : Bits} (e : m = m') (a k n h h') : (X.Encrypt t m a k n h).1.toList ++ (X.Encrypt t m a k n h).2.toList =
        (X.Encrypt t m' a k n h').1.toList ++ (X.Encrypt t m' a k n h').2.toList := by subst e; rfl
    rw [bits_encrypt]; dsimp only
    rw [congr ((bits _).trans (Vector.toList_cast ..)) _ _ _ _ (by simp at *; omega), e₁, e₂, toList_Truncate, toList_Tail, show (bitsOfBytesMsb C).length - t = 8 * (C.length - t / 8) by simp; omega,
      List.take_append_drop]
  · rintro ⟨h', e⟩
    have len : C.length = P.length + t / 8 := by simp [e]
    have e := (congrArg bitsOfBytesMsb e).trans (bits_encrypt t X K N P A h')
    have := X.Decrypt_of_Encrypt t (ct := Truncate (bitsOfBytesMsb C) (8 * (C.length - t / 8)))
      (by rw [toList_Truncate, e, List.take_left' (by simp; omega)]) (Tail (bitsOfBytesMsb C) t (by simp; omega))
      (by simp at *; omega)
    rw [if_yes (Vector.toList_inj.1 (by rw [toList_Tail, e, List.drop_left' (by simp)])), Option.map_eq_some_iff] at this
    obtain ⟨msg, d, e⟩ := this
    simp only [dif_no (show ¬C.length < t / 8 by omega), d]
    exact congrArg some (bitsOfBytesMsb_inj (by rw [bits, Vector.toList_cast, e]))

theorem aead_correct : (X.aead t).Correct := ⟨fun _ _ _ _ h _ => (aead_decrypt_iff ..).2 ⟨h, rfl⟩⟩

theorem aead_authentic (K N A C h) : ((X.aead t).decrypt K N A C h).isSome ↔ (X.aead t).Authentic K N A C :=
  Option.isSome_iff_exists.trans (exists_congr fun _ => aead_decrypt_iff ..)

end

/-! ## 5 Parallel modes -/

theorem ctx_eq (i : Fin D) : have := Degree.bounds (D := D); ctx i = Byte i ++ Byte (D - 1) ++ Zeros 112 := by
  ext j hj
  rw [Vector.getElem_append]
  split <;> simp [ctx, *, -Vector.toList_append]

theorem ctx_injective : Function.Injective (ctx (D := D)) := fun i j e => by
  have := Degree.bounds (D := D)
  rw [ctx_eq, ctx_eq] at e
  have e : Byte i = Byte j := (Vector.append_inj (Vector.append_inj e).1).1
  exact Fin.ext (by rw [← Byte_spec i (by omega), e, Byte_spec])

theorem ctx_one : ctx (D := 1) 0 = Zeros 128 := by decide +kernel

namespace AEGIS128X

/-- The blocks of `x` that instance `i` takes. -/
def share (x : Vector Bool (R D)) (i : Fin D) : Vector Bool 256 := padded x 128 i ++ padded x 128 (D + i)

theorem Init_instance (key nonce : Block) (i : Fin D) : (Init key nonce : State D)[i] =
    Repeat 10 (fun S => AEGIS128L.Update ((S.set 3 (S[3] ^^^ ctx i)).set 7 (S[7] ^^^ ctx i)) nonce key)
      #v[key ^^^ nonce, C1, C0, C1, key ^^^ nonce, key ^^^ C0, key ^^^ C1, key ^^^ C0] := by
  rw [Init, Repeat_map (fun V : State D => V[i]), Fin.getElem_fin, Vector.getElem_ofFn]
  intro V
  simp only [Id.run_pure, Update_instance, padded_concat]
  rw [Fin.getElem_fin, Vector.getElem_ofFn]

theorem Absorb_instance (V : State D) (a) (i : Fin D) : (Absorb V a)[i] = AEGIS128L.Absorb V[i] (share a i) := by
  rw [Absorb_eq, Update_instance, AEGIS128L.Absorb_eq, share, (padded_append ..).1, (padded_append ..).2,
    padded_half, padded_half, Nat.mul_zero, Nat.zero_add, Nat.mul_one]

theorem Enc_instance (V : State D) (x) (i : Fin D) : share (Enc V x).2 i = (AEGIS128L.Enc V[i] (share x i)).2 := by
  simp only [Enc, AEGIS128L.Enc, pair_Split]
  simp only [share, padded_halves, padded_xor, padded_half, padded_concat]
  rw [(padded_append ..).1, (padded_append ..).2, Nat.mul_zero, Nat.zero_add, Nat.mul_one]

omit [Degree D] in
private theorem Repeat_instance (V : State D) (u : Block) (i : Fin D) :
    (Repeat 7 (fun W => Update W (concat fun i : Fin D => V[2, i] ^^^ u) (concat fun i : Fin D => V[2, i] ^^^ u)) V)[i] =
      Repeat 7 (fun S => AEGIS128L.Update S (V[2, i] ^^^ u) (V[2, i] ^^^ u)) V[i] :=
  Repeat_map (fun V : State D => V[i]) (fun _ => by rw [Update_instance, padded_concat]) ..

omit [Degree D] in
/-- The tag is the sum of the tags of the instances. -/
theorem Finalize_eq (V : State D) (a m h) : Finalize V t a m h =
    (List.finRange D).foldl (fun tag i => tag ^^^ AEGIS128L.Finalize V[i] t a m h) (Zeros t) := by
  rcases TagLength.cases (tag_len_bits := t) with rfl | rfl <;>
    simp only [Finalize, AEGIS128L.Finalize, Nat.reduceEqDiff, dite_true, dite_false, List.forIn_pure_yield_eq_foldl,
      pure_bind, Id.run_pure, Repeat_instance, Vector.cast_rfl]
  rw [show Zeros 256 = Zeros 128 ++ Zeros 128 by decide +kernel]
  exact foldl_map_comm (fun p : Block × Block => p.1 ++ p.2) (fun _ _ => by simp only [xor_assoc]; exact (append_xor ..).symm) ..

end AEGIS128X

namespace AEGIS256X

theorem Init_instance (key nonce : Vector Bool 256) (i : Fin D) : (Init key nonce : State D)[i] =
    let (k0, k1) := pair (Split key 128)
    let (n0, n1) := pair (Split nonce 128)
    let step (S : AEGIS256.State) := AEGIS256.Update ((S.set 3 (S[3] ^^^ ctx i)).set 5 (S[5] ^^^ ctx i))
    Repeat 4 (fun S => step (step (step (step S k0) k1) (k0 ^^^ n0)) (k1 ^^^ n1))
      #v[k0 ^^^ n0, k1 ^^^ n1, C1, C0, k0 ^^^ C0, k1 ^^^ C1] := by
  have add (V : State D) : (addContext V)[i] = (V[i].set 3 (V[3, i] ^^^ ctx i)).set 5 (V[5, i] ^^^ ctx i) :=
    Vector.getElem_ofFn i.isLt
  simp only [Init, pair_Split]
  rw [Repeat_map (fun V : State D => V[i]), Fin.getElem_fin, Vector.getElem_ofFn]
  intro V
  simp only [Id.run_pure, Update_instance, padded_concat, add]

omit [Degree D] in
theorem Absorb_instance (V : State D) (a : Vector Bool (R D)) (i : Fin D) :
    (Absorb V a)[i] = AEGIS256.Absorb V[i] (padded a 128 i) := Update_instance ..

omit [Degree D] in
theorem Enc_instance (V : State D) (x : Vector Bool (R D)) (i : Fin D) :
    padded (Enc V x).2 128 i = (AEGIS256.Enc V[i] (padded x 128 i)).2 := by
  simp only [Enc, AEGIS256.Enc, padded_xor, padded_concat]

omit [Degree D] in
private theorem Repeat_instance (V : State D) (u : Block) (i : Fin D) :
    (Repeat 7 (fun W => Update W (concat fun i : Fin D => V[3, i] ^^^ u)) V)[i] =
      Repeat 7 (fun S => AEGIS256.Update S (V[3, i] ^^^ u)) V[i] :=
  Repeat_map (fun V : State D => V[i]) (fun _ => by rw [Update_instance, padded_concat]) ..

omit [Degree D] in
/-- The tag is the sum of the tags of the instances. -/
theorem Finalize_eq (V : State D) (a m h) : Finalize V t a m h =
    (List.finRange D).foldl (fun tag i => tag ^^^ AEGIS256.Finalize V[i] t a m h) (Zeros t) := by
  rcases TagLength.cases (tag_len_bits := t) with rfl | rfl <;>
    simp only [Finalize, AEGIS256.Finalize, Nat.reduceEqDiff, dite_true, dite_false, List.forIn_pure_yield_eq_foldl,
      pure_bind, Id.run_pure, Repeat_instance, Vector.cast_rfl]
  rw [show Zeros 256 = Zeros 128 ++ Zeros 128 by decide +kernel]
  exact foldl_map_comm (fun p : Block × Block => p.1 ++ p.2) (fun _ _ => by simp only [xor_assoc]; exact (append_xor ..).symm) ..

end AEGIS256X

private theorem AEGIS128X.share_one (x : Vector Bool (R 1)) : share x 0 = x := append_padded (n := 128) (m := 256) rfl x

private theorem AEGIS128X.Init_one (key nonce) : (Init key nonce : State 1)[0] = AEGIS128L.Init key nonce := by
  have := Init_instance (D := 1) key nonce 0
  simp only [ctx_one, xor_zeros, Vector.set_getElem_self] at this
  exact this

private theorem AEGIS256X.Init_one (key nonce) : (Init key nonce : State 1)[0] = AEGIS256.Init key nonce := by
  have := Init_instance (D := 1) key nonce 0
  simp only [ctx_one, xor_zeros, Vector.set_getElem_self] at this
  exact this

private theorem AEGIS128X.Absorb_one (V : State 1) (a) : (Absorb V a)[0] = AEGIS128L.Absorb V[0] a :=
  (Absorb_instance V a 0).trans (congrArg _ (share_one a))

private theorem AEGIS256X.Absorb_one (V : State 1) (a) : (Absorb V a)[0] = AEGIS256.Absorb V[0] a :=
  (Absorb_instance V a 0).trans (congrArg _ (padded_self a))

theorem Encrypt128_one (msg ad key nonce h) :
    (AEGIS128X 1).Encrypt t msg ad key nonce h = AEGIS128L.Encrypt t msg ad key nonce h :=
  (AEGIS128X 1).Encrypt_map AEGIS128L rfl (fun V : AEGIS128X.State 1 => V[0]) AEGIS128X.Init_one AEGIS128X.Absorb_one
    (fun V x => by have := AEGIS128X.Enc_instance V x 0; simp only [AEGIS128X.share_one] at this; exact this)
    (fun V t _ a m h => (AEGIS128X.Finalize_eq t V a m h).trans (zeros_xor _)) ..

theorem Encrypt256_one (msg ad key nonce h) :
    (AEGIS256X 1).Encrypt t msg ad key nonce h = AEGIS256.Encrypt t msg ad key nonce h :=
  (AEGIS256X 1).Encrypt_map AEGIS256 rfl (fun V : AEGIS256X.State 1 => V[0]) AEGIS256X.Init_one AEGIS256X.Absorb_one
    (fun V x => (padded_self _).symm.trans ((AEGIS256X.Enc_instance V x 0).trans (congrArg (fun x => (AEGIS256.Enc V[0] x).2) (padded_self x))))
    (fun V t _ a m h => (AEGIS256X.Finalize_eq t V a m h).trans (zeros_xor _)) ..

theorem Decrypt128_one (ct tag ad key nonce h) :
    (AEGIS128X 1).Decrypt t ct tag ad key nonce h = AEGIS128L.Decrypt t ct tag ad key nonce h :=
  Option.ext fun _ => by rw [Decrypt_iff, Decrypt_iff, Encrypt128_one]

theorem Decrypt256_one (ct tag ad key nonce h) :
    (AEGIS256X 1).Decrypt t ct tag ad key nonce h = AEGIS256.Decrypt t ct tag ad key nonce h :=
  Option.ext fun _ => by rw [Decrypt_iff, Decrypt_iff, Encrypt256_one]

theorem Stream128_one (len key nonce h) :
    (AEGIS128X 1).Stream len key nonce h = AEGIS128L.Stream len key nonce h := by
  simp only [Variant.Stream, Encrypt128_one]

theorem Stream256_one (len key nonce h) :
    (AEGIS256X 1).Stream len key nonce h = AEGIS256.Stream len key nonce h := by
  simp only [Variant.Stream, Encrypt256_one]

private theorem card_vector (α : Type) (n : ℕ) : Nat.card (Vector α n) = Nat.card α ^ n := by
  rw [Nat.card_congr (β := Fin n → α) ⟨fun v i => v[i], .ofFn, fun _ => by ext; simp, fun _ => by ext; simp⟩]
  simp [Nat.card_fun]

/-- The rates, and the sizes of the states: a state of `s` bits has `2^s` values. -/
theorem table1 :
    (AEGIS128L.R = 256 ∧ Nat.card AEGIS128L.State = 2 ^ 1024) ∧
    (AEGIS128X2.R = 512 ∧ Nat.card AEGIS128X2.State = 2 ^ 2048) ∧
    (AEGIS128X4.R = 1024 ∧ Nat.card AEGIS128X4.State = 2 ^ 4096) ∧
    (AEGIS256.R = 128 ∧ Nat.card AEGIS256.State = 2 ^ 768) ∧
    (AEGIS256X2.R = 256 ∧ Nat.card AEGIS256X2.State = 2 ^ 1536) ∧
    (AEGIS256X4.R = 512 ∧ Nat.card AEGIS256X4.State = 2 ^ 3072) := by
  simp only [card_vector, Nat.card_eq_fintype_card, Fintype.card_bool, ← pow_mul, Nat.reduceMul, and_self]

/-! ## 7 AEGIS as a stream cipher -/

section
variable (X : Variant) [X.Lawful]

/-- The stream is the encryption of zeros, for every length of stream and tag. -/
theorem Stream_eq (len key nonce) (h : len ≤ 8 * P_MAX) :
    (X.Stream len key nonce h).toList = (X.Encrypt t (Zeros len) [] key nonce).1.toList := by
  unfold Variant.Stream
  split
  · subst len; exact (List.length_eq_zero_iff.1 (by simp)).symm
  · rw [ct_tagLength t X 128]; rfl

/-- The stream needs no `Finalize`, and the state absorbs a constant. -/
theorem getElem_Stream (len key nonce h) (i : ℕ) (hi : i < len) : (X.Stream len key nonce h)[i] =
    (X.z (Repeat (i / X.R) (X.Absorb · (Zeros _)) (X.Init key nonce)))[i % X.R]'(Nat.mod_lt _ (Nat.pos_of_neZero _)) := by
  have after (S k) : X.after S (Zeros len) k = Repeat k (X.Absorb · (Zeros _)) S := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [X.after_succ, ih]; congr 1; ext j
      by_cases h : X.R * k + j < len <;> simp [h]
  have : X.absorb (X.Init key nonce) [] = X.Init key nonce := by
    have := Nat.pos_of_neZero X.R
    rw [Variant.absorb, show ceilDiv _ X.R = 0 from Nat.div_eq_of_lt (by simp; omega)]; rfl
  rw [← Vector.getElem_toList (by simpa), List.getElem_of_eq (Stream_eq 128 ..)]
  simp only [X.Encrypt_eq, after, this]
  simp

end

/-! ## 8 AEGIS as a message authentication code -/

namespace AEGISMAC128X
open AEGIS128X

omit [Degree D] in
/-- `tags` holds the tags of the instances, without the first if they have 256 bits. -/
theorem tags_eq (V : State D) (len h) : have := TagLength.cases (tag_len_bits := t)
    (finalizeInstances t V len h).2 = ((List.finRange D).drop (if t = 128 then 0 else 1)).flatMap fun i =>
      (AEGIS128L.Finalize V[i] t len t).toList := by
  rcases TagLength.cases (tag_len_bits := t) with rfl | rfl <;>
    simp only [finalizeInstances, AEGIS128L.Finalize, Nat.reduceEqDiff, dite_true, dite_false, ite_true, ite_false,
      List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, Vector.cast_rfl, ← Repeat_instance]
  · rw [List.foldl_append_eq_append]; rfl
  · refine .trans ?_ (foldl_between_append _); rfl

omit [Degree D] in
/-- `tags` ends in a partial block exactly if the tag has 128 bits and `D` is odd. -/
theorem length_tags (V : State D) (len h) :
    (finalizeInstances t V len h).2.length % 256 = if t = 128 ∧ D % 2 = 1 then 128 else 0 := by
  rw [tags_eq]
  rcases TagLength.cases (tag_len_bits := t) with rfl | rfl <;> simp [List.length_flatMap, List.map_const']
  split <;> omega

/-- The tags are absorbed into the first state, which is finalized as in AEGIS-128L. -/
theorem FinalizeMac_eq (V : State D) (len h) :
    have := TagLength.cases (tag_len_bits := t); have := Degree.bounds (D := D)
    FinalizeMac t V len h =
      if D = 1 then AEGIS128L.Finalize V[0] t len t else
        let (V', tags) := finalizeInstances t V len h
        AEGIS128L.Finalize ((Split tags 256).toList.foldl AEGIS128L.Absorb V'[0]) t D t := by
  intro _ bounds
  have first (W : State D) (M0 M1) : (Update W M0 M1)[0] = AEGIS128L.Update W[0] (padded M0 128 0) (padded M1 128 0) :=
    Update_instance W M0 M1 ⟨0, by omega⟩
  have absorb (W : State D) (x0 x1 : Block) (h) :
      (Absorb W ((ZeroPad x0 (128 * D) ++ ZeroPad x1 (128 * D)).cast h))[0] = AEGIS128L.Update W[0] x0 x1 := by
    have := ceilDiv_lanes D
    rw [Absorb_eq, first]
    refine congrArg₂ _ ?_ ?_ <;> ext j hj <;> simp [Vector.getElem?_append, show j < 128 * D by omega, *]
  have last (W : State D) (x : Block) (h) : (Repeat 7 (fun W => Update W ((ZeroPad x (128 * D)).cast h)
      ((ZeroPad x (128 * D)).cast h)) W)[0] = Repeat 7 (AEGIS128L.Update · x x) W[0] :=
    Repeat_map (fun V : State D => V[0]) (fun W => by
      rw [first, padded_cast, padded_padded _ (by omega), padded_self]) ..
  by_cases one : D = 1
  · subst one
    have : (finalizeInstances t V len h).1[0] = Repeat 7 (fun S => AEGIS128L.Update S
        (V[0][2] ^^^ (LE64 len ++ LE64 t)) (V[0][2] ^^^ (LE64 len ++ LE64 t))) V[0] := by
      unfold finalizeInstances; split <;> exact Repeat_instance V _ 0
    simp only [FinalizeMac, AEGIS128L.Finalize, Nat.lt_irrefl, ite_true, ite_false, this]
    split <;> rfl
  · simp only [FinalizeMac, AEGIS128L.Finalize, one, show D > 1 by omega, ite_true, ite_false,
      List.forIn_pure_yield_eq_foldl, pure_bind]
    rw [last, foldl_map_comm (G := AEGIS128L.Absorb) (fun V : State D => V[0]) fun W v =>
      absorb W (pair (Split v 128)).1 (pair (Split v 128)).2 _]
    split <;> rfl

theorem Mac_one (data key nonce h) : Mac t 1 data key nonce h = AEGISMAC128L.Mac t data key nonce h := by
  simp only [Mac, AEGISMAC128L.Mac, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, FinalizeMac_eq, ite_true]
  rw [foldl_map_comm (fun V : State 1 => V[0]) Absorb_one, Init_one]

/-- Padding a block to `R` bits or to `R / 2` gives `Update` the same blocks. -/
theorem padding (x : Block) (i : Fin D) :
    have := ceilDiv_lanes D
    have : ceilDiv 128 (R D) = 1 := ceilDiv_block (by have := Degree.bounds (D := D); simp [R]; omega)
    (Split (ZeroPad x (R D)) 128)[i.val]'(by simp [*, R]; omega) =
      (Split (ZeroPad x (128 * D)) 128)[i.val]'(by simp [*]) := by
  simp only [Split_eq, padded_ZeroPad]

end AEGISMAC128X

namespace AEGISMAC256X
open AEGIS256X

omit [Degree D] in
/-- `tags` holds the tags of the instances but the first. -/
theorem tags_eq (V : State D) (len h) : have := TagLength.cases (tag_len_bits := t)
    (finalizeInstances t V len h).2 = ((List.finRange D).drop 1).flatMap fun i =>
      (AEGIS256.Finalize V[i] t len t).toList := by
  rcases TagLength.cases (tag_len_bits := t) with rfl | rfl <;>
    simp only [finalizeInstances, AEGIS256.Finalize, Nat.reduceEqDiff, dite_true, dite_false, ite_true, ite_false,
      List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, Vector.cast_rfl, ← Repeat_instance] <;>
    refine .trans ?_ (foldl_between_append _) <;> rfl

omit [Degree D] in
/-- `tags` consists of whole blocks. -/
theorem length_tags (V : State D) (len h) : (finalizeInstances t V len h).2.length % 128 = 0 := by
  rw [tags_eq]
  rcases TagLength.cases (tag_len_bits := t) with rfl | rfl <;> simp [List.length_flatMap, List.map_const']
  omega

/-- The tags are absorbed into the first state, which is finalized as in AEGIS-256. -/
theorem FinalizeMac_eq (V : State D) (len h) :
    have := TagLength.cases (tag_len_bits := t); have := Degree.bounds (D := D)
    FinalizeMac t V len h =
      if D = 1 then AEGIS256.Finalize V[0] t len t else
        let (V', tags) := finalizeInstances t V len h
        AEGIS256.Finalize ((Split tags 128).toList.foldl AEGIS256.Absorb V'[0]) t D t := by
  intro _ bounds
  have first (W : State D) (x : Block) (h) : (Update W ((ZeroPad x (R D)).cast h))[0] = AEGIS256.Update W[0] x := by
    refine (Update_instance W _ ⟨0, by omega⟩).trans ?_
    rw [padded_cast, padded_padded _ (by simp; omega), padded_self]; rfl
  have last (W : State D) (x : Block) (h) : (Repeat 7 (Update · ((ZeroPad x (R D)).cast h)) W)[0] =
      Repeat 7 (AEGIS256.Update · x) W[0] := Repeat_map (fun V : State D => V[0]) (fun W => first W x h) ..
  by_cases one : D = 1
  · subst one
    have : (finalizeInstances t V len h).1[0] =
        Repeat 7 (AEGIS256.Update · (V[0][3] ^^^ (LE64 len ++ LE64 t))) V[0] := by
      unfold finalizeInstances; split <;> exact Repeat_instance V _ 0
    simp only [FinalizeMac, AEGIS256.Finalize, Nat.lt_irrefl, ite_true, ite_false, this]
    split <;> rfl
  · simp only [FinalizeMac, AEGIS256.Finalize, one, show D > 1 by omega, ite_true, ite_false,
      List.forIn_pure_yield_eq_foldl, pure_bind, Absorb]
    rw [last, foldl_map_comm (G := AEGIS256.Absorb) (fun V : State D => V[0]) fun W v => first W v _]
    split <;> rfl

theorem Mac_one (data key nonce h) : Mac t 1 data key nonce h = AEGISMAC256.Mac t data key nonce h := by
  simp only [Mac, AEGISMAC256.Mac, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, FinalizeMac_eq, ite_true]
  rw [foldl_map_comm (fun V : State 1 => V[0]) Absorb_one, Init_one]

end AEGISMAC256X

/-! ## 9 Security considerations -/

section
variable (X : Variant) [X.Lawful]

/-- Under one key, nonce and associated data, two ciphertexts differ as the messages do, as far as the first block in
which these differ. -/
theorem reused_nonce (t' : ℕ) [TagLength t'] (msg msg' ad key nonce h h') (i : ℕ)
    (hi : i < List.length msg ∧ i < List.length msg')
    (before : msg.take (X.R * (i / X.R)) = msg'.take (X.R * (i / X.R))) :
    ((X.Encrypt t msg ad key nonce h).1[i] ^^ (X.Encrypt t' msg' ad key nonce h').1[i]) = (msg[i] ^^ msg'[i]) := by
  have after (S k) (hk : k ≤ i / X.R) : X.after S msg k = X.after S msg' k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [X.after_succ, X.after_succ, ih (by omega)]; congr 1; ext j hj
      have := Nat.mul_le_mul_left X.R hk
      have e := congrArg (·[X.R * k + j]?) before
      rw [Nat.mul_succ] at this
      simp only [List.getElem?_take, show X.R * k + j < X.R * (i / X.R) by omega, ite_true] at e
      simp [e]
  simp only [X.Encrypt_eq, Vector.getElem_ofFn, Fin.getElem_fin, after _ _ le_rfl]
  exact (by decide : ∀ a b z : Bool, ((a ^^ z) ^^ (b ^^ z)) = (a ^^ b)) _ _ _

/-- The first block needs no condition. -/
theorem reused_nonce_first (t' : ℕ) [TagLength t'] (msg msg' ad key nonce h h') (i : ℕ)
    (hi : i < X.R ∧ i < List.length msg ∧ i < List.length msg') :
    ((X.Encrypt t msg ad key nonce h).1[i] ^^ (X.Encrypt t' msg' ad key nonce h').1[i]) = (msg[i] ^^ msg'[i]) :=
  reused_nonce t X t' _ _ _ _ _ _ _ i hi.2 (by simp [Nat.div_eq_of_lt hi.1])

omit [X.Lawful] in
/-- Among all choices of `q` nonces, those with a repetition are at most one in `2^|nonce| / (q choose 2)`. -/
theorem random_nonces (q : ℕ) :
    Nat.card {ω : Fin q → Vector Bool (8 * X.K_LEN) // ¬Function.Injective ω} * 2 ^ (8 * X.K_LEN) ≤
      q.choose 2 * Nat.card (Fin q → Vector Bool (8 * X.K_LEN)) := by
  have card : Nat.card (Vector Bool (8 * X.K_LEN)) = 2 ^ (8 * X.K_LEN) := by simp [card_vector]
  have : Finite (Vector Bool (8 * X.K_LEN)) := Nat.finite_of_card_ne_zero (by simp [card])
  have pairs : Nat.card {p : Fin q × Fin q // p.1 < p.2} = q.choose 2 := by
    simpa [Fintype.card_subtype] using Fintype.card_product_filter_lt (α := Fin q)
  -- A choice with a repetition is determined by the two places and by all nonces but the later one.
  have repeated (ω : {ω : Fin q → Vector Bool (8 * X.K_LEN) // ¬Function.Injective ω}) :
      ∃ p : {p : Fin q × Fin q // p.1 < p.2}, ω.1 p.1.1 = ω.1 p.1.2 := by
    obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.1 ω.2
    rcases lt_or_gt_of_ne ne with h | h
    exacts [⟨⟨(i, j), h⟩, e⟩, ⟨⟨(j, i), h⟩, e.symm⟩]
  choose p hp using repeated
  rw [← card, ← pairs, ← Nat.card_prod, ← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun x => (p x.1, Function.update x.1.1 (p x.1).1.2 x.2)) ?_
  rintro ⟨ω, n⟩ ⟨ω', n'⟩ e
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  dsimp only at e₁ e₂
  have other (k) (hk : k ≠ (p ω).1.2) : ω.1 k = ω'.1 k := by simpa [← e₁, hk] using congrFun e₂ k
  refine Prod.ext (Subtype.ext (funext fun k => ?_)) (by simpa [← e₁] using congrFun e₂ (p ω).1.2)
  by_cases hk : k = (p ω).1.2
  · rw [hk, ← hp, other _ (p ω).2.ne, e₁, hp]
  · exact other k hk

omit [X.Lawful] in
/-- Up to `2^48` random nonces of 128 bits repeat with a probability of at most `2^-33`. -/
theorem random_nonces_128 (hX : X = AEGIS128L ∨ X = AEGIS128X D) (q : ℕ) (hq : q ≤ 2 ^ 48) :
    Nat.card {ω : Fin q → Vector Bool (8 * X.K_LEN) // ¬Function.Injective ω} * 2 ^ 33 ≤
      Nat.card (Fin q → Vector Bool (8 * X.K_LEN)) := by
  have := random_nonces X q
  have pairs : q.choose 2 ≤ 2 ^ 95 := by
    have := Nat.mul_le_mul hq ((Nat.sub_le q 1).trans hq)
    rw [Nat.choose_two_right]; omega
  rw [show 2 ^ (8 * X.K_LEN) = 2 ^ 128 by rcases hX with rfl | rfl <;> rfl] at this
  replace := this.trans (Nat.mul_le_mul_right _ pairs)
  exact (by omega : ∀ a b : ℕ, a * 2 ^ 128 ≤ 2 ^ 95 * b → a * 2 ^ 33 ≤ b) _ _ this

theorem hashedAD_correct (H : Hash) (h : H.L ≤ A_MAX) : (X.hashedAD t H h).Correct :=
  ⟨fun _ _ _ _ ⟨a, b, c, _⟩ ⟨_, _, _, d⟩ =>
    (aead_correct t X).decrypt_encrypt _ _ _ _ ⟨a, b, c, by simpa⟩ ⟨a, b, by simpa, d⟩⟩

theorem derivedKey_correct (H : Hash) (h : H.B + X.K_LEN < H.max ∧ H.B + H.L + 2 < H.max) :
    (X.derivedKey t H h).Correct :=
  ⟨fun _ _ _ _ ⟨a, b, c, _⟩ ⟨_, _, _, d⟩ =>
    (aead_correct t X).decrypt_encrypt _ _ _ _ ⟨a, b, c, Nat.zero_le _⟩ ⟨a, b, Nat.zero_le _, d⟩⟩

/-- SHA-256 meets the conditions on lengths. -/
theorem committing_example : have := X.sizes
    (X.hashedAD t Fips180.SHA256.bytes).Correct ∧ (X.derivedKey t Fips180.SHA256.bytes).Correct :=
  ⟨hashedAD_correct .., derivedKey_correct ..⟩

omit [X.Lawful] in
/-- The key and the nonce enter through `Init` alone. -/
theorem Init_only {key nonce key' nonce'} (e : X.Init key nonce = X.Init key' nonce') (x ad tag h) :
    X.Encrypt t x ad key nonce h = X.Encrypt t x ad key' nonce' h ∧
      X.Decrypt t x tag ad key nonce h = X.Decrypt t x tag ad key' nonce' h := by
  simp only [Variant.Encrypt, Variant.Decrypt, e, and_self]

/-- Associated data that differ only in the zeros that pad the last block give the same `ct`. -/
theorem ct_padding (msg ad ad' key nonce h h') (e : (ZeroPad ad X.R).toList = (ZeroPad ad' X.R).toList) :
    (X.Encrypt t msg ad key nonce h).1 = (X.Encrypt t msg ad' key nonce h').1 := by
  have (S : X.State) : X.absorb S ad = X.absorb S ad' := by rw [← X.foldl_Absorb, ← X.foldl_Absorb, e]
  simp only [X.Encrypt_eq, this]

/-- One zero byte and two zero bytes are such data. -/
theorem ct_padding_example (msg key nonce h h') :
    (AEGIS128L.Encrypt t msg (Zeros 8) key nonce h).1 = (AEGIS128L.Encrypt t msg (Zeros 16) key nonce h').1 :=
  ct_padding t AEGIS128L _ _ _ _ _ _ _ (by decide +kernel)

end

end Standards.Rfc10032
