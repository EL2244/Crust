import Standards.Sp80056c.Lemmas
import Theorems.Rfc7518Second.Keys
import Theorems.Sp80056a.ECC

/-! # RFC 7518: the two texts agree on content encryption and key management -/
namespace Standards.Rfc7518Second.Agree
open Rfc7515Second Rfc7516Second Rfc7515Second.Agree Rfc7516Second.Agree Format
set_option exponentiation.threshold 2047

/-! ## 5.2.1 -/

theorem CBC_PKCS7_eq {n : Rfc8017.Positive} (cipher : Rfc8018.BlockCipher n 16) (K IV) :
    CBC_PKCS7_ENC cipher K IV = (Rfc8018.CBC_Pad 16 n cipher IV).encrypt K ∧
    CBC_PKCS7_DEC cipher K IV = (Rfc8018.CBC_Pad 16 n cipher IV).decrypt K := by
  refine ⟨rfl, funext fun E => ?_⟩
  simp only [CBC_PKCS7_DEC, Rfc8018.CBC_Pad]
  split
  next h =>
    rw [dif_no (by omega)]
    ext P
    rw [pkcs7_bijective]
    exact ⟨fun e => e ▸ Rfc8018.separate_PS 16 P, Rfc8018.eq_of_separate 16 (by simp [h])⟩
  next h => rw [dif_yes (by omega)]

/-! ## 5.2.2 -/

/-- An instance in the first text, which asks more of the lengths. -/
abbrev composite (X : AES_CBC_HMAC_SHA2) (h : 0 < X.ENC_KEY_LEN ∧ X.MAC_KEY_LEN ≤ X.hash.L) : Rfc7518.AES_CBC_HMAC_SHA2 where
  ENC_KEY_LEN := X.ENC_KEY_LEN
  MAC_KEY_LEN := X.MAC_KEY_LEN
  T_LEN := X.T_LEN
  H := X.hash
  CBC_PKCS7 := Rfc8018.CBC_Pad 16 ⟨_, h.1⟩ X.cipher
  sizes := ⟨fun _ => rfl, X.truncates, h.2⟩

section
variable (X : AES_CBC_HMAC_SHA2) (h) (K : Vector Byte (X.MAC_KEY_LEN + X.ENC_KEY_LEN)) (IV : Vector Byte 16) (A : Bytes)

/-! ## 5.2.2.1 -/

theorem keys_eq : (composite X h).keys K = (X.MAC_KEY K, X.ENC_KEY K) := by
  refine Prod.ext ?_ ?_ <;> ext i hi : 1 <;>
    simp [Rfc7518.AES_CBC_HMAC_SHA2.keys, AES_CBC_HMAC_SHA2.MAC_KEY, AES_CBC_HMAC_SHA2.ENC_KEY, Sec1.rightmost, composite]

theorem AL_eq : (AES_CBC_HMAC_SHA2.AL A).toOption =
    if h : 8 * A.length < 2 ^ 64 then some (Rfc7518.AES_CBC_HMAC_SHA2.AL A h) else none := by
  simp only [AES_CBC_HMAC_SHA2.AL, toOption_bind, toOption_ensure, guard_then]
  split
  next h => exact congrArg some (digits_eq_bytesBE h)
  next => rfl

theorem M_eq (E) : (X.M K IV A E).toOption = (composite X h).M (X.MAC_KEY K) A IV E := by
  have := X.hash.sizes
  simp only [AES_CBC_HMAC_SHA2.M, MAC, Rfc7518.AES_CBC_HMAC_SHA2.M, toOption_bind, AL_eq]
  by_cases a : 8 * A.length < 2 ^ 64
  · simp only [a, dite_true, some_then, toOption_dite]
    refine dite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    simp; omega
  · rw [dif_no a, dif_no fun c => a c.1]; rfl

theorem encrypt_eq (P) : (X.encrypt K IV A P).toOption = (composite X h).contentEncryption.encrypt K IV A P := by
  simp only [AES_CBC_HMAC_SHA2.encrypt, AES_CBC_HMAC_SHA2.T, ← M_eq X h, Rfc7518.AES_CBC_HMAC_SHA2.contentEncryption,
    Rfc7518.AES_CBC_HMAC_SHA2.encrypt, keys_eq]
  change _ = Option.map _ ((X.M K IV A (CBC_PKCS7_ENC X.cipher (X.ENC_KEY K) IV P)).toOption >>= _)
  cases X.M .. <;> rfl

/-! ## 5.2.2.2 -/

/-- The first text compares `MAC_KEY_LEN` octets. -/
theorem decrypt_eq (l : X.T_LEN = X.MAC_KEY_LEN) (E T) : (X.decrypt K IV A E T).toOption = (composite X h).decrypt K IV A E T := by
  simp only [AES_CBC_HMAC_SHA2.decrypt, AES_CBC_HMAC_SHA2.T, toOption_bind, M_eq X h, Rfc7518.AES_CBC_HMAC_SHA2.decrypt, keys_eq,
    toOption_require, toOption_ensure, toOption_pure, bind_assoc, some_then, toList_first, l,
    (CBC_PKCS7_eq (n := ⟨_, h.1⟩) X.cipher _ IV).2, eq_comm (b := T)]
  rfl

end

/-! ## 5.3 -/

theorem GCM_encrypt (s : Size) (K IV A P) : (GCM.encrypt s K IV A P).toOption =
    (Rfc7518.AES_GCM.encrypt (aes s) (K.cast (by cases s <;> rfl)) IV A P).map fun (C, T) => (C.toList, T.toList) := by
  simp only [GCM.encrypt, Rfc7518.AES_GCM.encrypt, Rfc5116.encryptGCM]
  split
  next h =>
    have : onBits (s.aes.encrypt K) = Rfc3394.AES (Nr := (aes s).Nr) (K.cast (by cases s <;> rfl) : (aes s).Key) := by
      cases s <;> rfl
    simp only [this, toOption_pure, Option.map_some, List.splitAt_eq, Option.some.injEq, Prod.mk.injEq]
    constructor <;> refine bitsOfBytesMsb_inj ?_
    · rw [bitsOfBytesMsb_take]
      simp only [bitsOfBytesMsb_bytesOfBitsMsb, Vector.toList_cast, Vector.toList_append]; exact List.take_left' (by simp)
    · rw [bitsOfBytesMsb_drop]
      simp only [bitsOfBytesMsb_bytesOfBitsMsb, Vector.toList_cast, Vector.toList_append]; exact List.drop_left' (by simp)
  next => rfl

theorem GCM_decrypt (s : Size) (K IV A C T) : (GCM.decrypt s K IV A C T).toOption =
    (·.toList) <$> Rfc7518.AES_GCM.decrypt (aes s) (K.cast (by cases s <;> rfl)) IV A C T := by
  ext P
  rw [← eq_ok, GCM.decrypt_iff, eq_ok, GCM_encrypt]; exact Rfc7518.AES_GCM.decrypt_eq_some.symm

/-! ## 5.1 -/

theorem encryptions_eq (s) :
    Rfc7518.encryptions.lookup s = (Encryption.named.read s).map fun a => content a.content := by
  have names : Encryption.all.map Encryption.named.write = Rfc7518.encryptions.map (·.1) := by decide +kernel
  simp only [Encryption.all, Size.all, Rfc7518.encryptions, List.flatMap_cons, List.flatMap_nil, List.map, List.cons_append,
    List.nil_append, List.cons.injEq] at names
  have cbc (s : Size) (h) : content s.cbc.content = (composite s.cbc h).contentEncryption := by
    simp only [content, AES_CBC_HMAC_SHA2.content, encrypt_eq _ h, decrypt_eq _ h _ _ _ rfl]; rfl
  have gcm (s : Size) : content s.gcm = Rfc7518.AES_GCM.contentEncryption (aes s) := by
    simp only [content, Size.gcm, GCM_encrypt, GCM_decrypt]; cases s <;> rfl
  refine lookup_eq Encryption.named_bijective (fun a => ?_) (by decide +kernel) s
  rcases a with s | s <;> rw [Encryption.content]
  · rw [cbc s (by cases s <;> decide)]; cases s <;> simp only [names] <;> rfl
  · rw [gcm]; cases s <;> simp only [names] <;> rfl

/-! ## 7.3.2 -/

theorem algorithms_eq (deflate : Format Bytes Bytes) :
    SameAlgorithms (algorithms deflate) ⟨(Rfc7518.encryptions.lookup ·), ⟨deflate.write, deflate.read⟩, fun _ => none⟩ := by
  refine ⟨fun s => ?_, fun s => by simp only [algorithms]; split <;> rfl⟩
  simp only [encryptions_eq, algorithms, supported, toOption_require]
  rcases e : ascii.read s with _ | a
  · rw [ascii_names.2.2 e]; rfl
  · rw [(ascii_bijective ..).1 e]; simp [Function.comp_def]

/-! ## 4.4 -/

theorem semiblocks_write {n} (B : Vector Rfc3394.Block64 n) :
    (semiblocks n).write B = (Sec1.bitsToOctets (Sec1.whole B.flatten.toList)).toList := by
  refine bitsOfBytesMsb_inj ?_
  rw [← Sec1.octetsToBits_eq, Sec1.octetsToBits_bitsToOctets, show 8 * ceilDiv _ 8 - _ = 0 by simp [ceilDiv]; omega]
  rw [Sec1.whole, toList_first, List.take_length, semiblocks,
    show B.flatten.toList = B.toList.flatMap (·.toList) by
      rcases B with ⟨⟨B⟩, rfl⟩; simp [Vector.flatten, List.flatMap, Function.comp_def]; rfl]
  simp only [List.replicate, List.nil_append]
  induction B.toList <;> simp_all [bitsOfBytesMsb_bytesOfBitsMsb]

theorem semiblocks_read {n X} (h : (bitsOfBytesMsb X).length = n * 64) :
    (semiblocks n).read X = some (Sp80038a.segments n 64 (bitsOfBytesMsb X) h) := by
  simp only [semiblocks, Sp80038a.segments]
  rw [dif_yes (by simp at h; omega)]
  refine congrArg some (congrArg _ (funext fun i => Vector.toList_inj.1 ?_))
  simp [bitsOfBytesMsb_take, bitsOfBytesMsb_drop, ← Nat.mul_assoc, List.take_take]

/-- The cipher of a role. -/
def wrap (s : Size) : Role → (aes s).Key → Rfc7518.Cipher
  | .producer _ => Rfc7518.AES_KW.wrap (aes s)
  | .recipient => Rfc7518.AES_KW.unwrap (aes s)

theorem KW_eq (s : Size) (role) (K : (aes s).Key) (X) : (KW s role K.toList X).toOption = wrap s role K X := by
  have key {n} (K : Vector Byte n) : bytesOfBitsMsb (Sec1.octetsToBits K) = K :=
    Vector.toList_inj.1 (bitsOfBytesMsb_inj (by rw [bitsOfBytesMsb_bytesOfBitsMsb, Sec1.octetsToBits_eq]))
  have read {n} {β : Type} (f : _ → Option β) : (semiblocks n).read X >>= f = if h : (bitsOfBytesMsb X).length = n * 64 then
      f (Sp80038a.segments n 64 (bitsOfBytesMsb X) h) else none := by
    split
    next h => rw [semiblocks_read h]; rfl
    next h => rw [semiblocks]; simp only; rw [dif_no (by simp at h; omega)]; rfl
  have size : sized .noKey s.octets K.toList = .ok (K.cast (by cases s <;> rfl)) := by
    cases s <;> exact congrArg (require _) (length_read K)
  simp only [KW, size]
  cases role <;>
    simp only [toOption_bind, toOption_ok, some_then, toOption_dite, toOption_require, toOption_map, toOption_pure,
      toOption_throw, read, wrap, Rfc7518.AES_KW.wrap, Rfc7518.AES_KW.unwrap, Sec1.WRAP.wrap, Sec1.WRAP.unwrap, key,
      Rfc3394.Indexed.wrap_eq, Rfc3394.Indexed.unwrap_eq, semiblocks_write] <;>
    generalize e : (Sec1.octetsToBits (Sec1.whole X)).toList = B <;>
    obtain rfl : bitsOfBytesMsb X = B := by simpa [Sec1.octetsToBits_eq] using e
  all_goals
    rw [show X.length / 8 = (bitsOfBytesMsb X).length / 64 by simp; omega]
    split <;> rename_i a
    · split <;> rename_i b
      · rw [dif_yes ⟨b, a⟩]; cases s <;> simp [Option.map_eq_bind, Option.bind_assoc, semiblocks_write] <;> rfl
      · rw [dif_no fun c => b c.1]; rfl
    · rw [dif_no fun c => a c.2]; rfl

/-! ## 4.6.2 -/

theorem bits_digits (x) : bitsOfBytesMsb (digits 8 4 x) = bitsMsb (.ofNat 32 x) := by
  refine natOfBitsMsb_inj (by simp) ?_
  rw [natOfBitsMsb_bitsOfBytesMsb, ← number_bytes, number_digits]
  simp [natOfBitsMsb, bitsMsb, natOfBitsLsb_bitsLsb]

theorem counted_eq (X) : (counted X).toOption.map bitsOfBytesMsb = Rfc7518.ECDH_ES.counted X := by
  simp only [counted, Rfc7518.ECDH_ES.counted, toOption_bind, toOption_ensure, guard_then, toOption_pure]
  split
  next h => simp [bits_digits, Sp80056a.Counted.bits, binary, BitVec.ofNatLT_eq_ofNat]
  next => rfl

theorem concatKDF_eq (Z info n) : (concatKDF Z info n).toOption =
    bytesOfBitsMsb <$> Rfc7518.ECDH_ES.ConcatKDF (8 * n) (bitsOfBytesMsb info) Z := by
  have := Sp80056c.OneStep.KDM_eq (Sp80056c.Option1 (L := 8 * n) Sp80056c.SHA_256 (2 ^ 64 - 1) (by simp [Sp80056c.SHA_256]))
    Z (bitsOfBytesMsb info)
  change (Rfc7518.ECDH_ES.ConcatKDF ..).map _ = _ at this
  simp only [concatKDF, toOption_dite, toOption_pure, toOption_throw]
  split
  next h =>
    rw [dif_yes ⟨by omega, by change _ ≤ _ * 256; omega, by change _ ≤ 2 ^ 64 - 1; simp; omega⟩] at this
    obtain ⟨K, hK, e⟩ := Option.map_eq_some_iff.1 this
    rw [hK]
    refine congrArg some (Vector.toList_inj.1 (bitsOfBytesMsb_inj ?_))
    rw [bitsOfBytesMsb_bytesOfBitsMsb, e]
    generalize hf : Sp80056c.OneStep.K _ Z _ _ = f
    generalize hr : ceilDiv (8 * n) (Sp80056c.Auxiliary.H_outputBits _) = r
    replace hr : n ≤ r * 32 := by have : ceilDiv (8 * n) 256 = r := hr; unfold ceilDiv at this; omega
    have blocks (r) : (List.range r).flatMap (fun i => (f (i + 1)).toList) =
        bitsOfBytesMsb ((List.range r).flatMap fun i => bytesOfBitsMsb (n := 32) (f (i + 1))) := by
      induction r <;> simp_all [List.range_succ]; exact (bitsOfBytesMsb_bytesOfBitsMsb (n := 32) _).symm
    have length (r) : ((List.range r).flatMap fun i => (bytesOfBitsMsb (n := 32) (f (i + 1))).toList).length = r * 32 := by
      induction r <;> simp_all [List.range_succ, Nat.succ_mul]
    have get (r a) (h : a < r * 32) : ((List.range r).flatMap fun i =>
        (bytesOfBitsMsb (n := 32) (f (i + 1))).toList)[a]'(length r ▸ h) =
          (bytesOfBitsMsb (n := 32) (f (a / 32 + 1)))[a % 32] := by
      induction r with
      | zero => omega
      | succ r ih =>
        simp only [List.range_succ, List.flatMap_append, List.getElem_append, length]
        split
        · exact ih ‹_›
        · simp [show a / 32 = r by omega, show a % 32 = a - r * 32 by omega]
    rw [blocks, ← bitsOfBytesMsb_take]
    refine congrArg _ (List.ext_getElem (by simp only [List.length_take, length]; simp; omega) fun a ha _ => ?_)
    simp only [Vector.length_toList] at ha
    rw [List.getElem_take, get r a (by omega), ← hf]
    simp only [Vector.getElem_toList, Vector.getElem_ofFn, bitsOfBytesMsb_append, bits_digits]; rfl
  next h =>
    rw [dif_no fun c => h ⟨by have : _ ≤ 2 ^ 64 - 1 := c.2.2; simp at this; omega, by omega,
      by have : _ ≤ _ * 256 := c.2.1; omega⟩, Option.map_eq_none_iff] at this
    rw [this]; rfl

variable [Given]

omit [Given] in
theorem parameter_eq {α : Type} (f : Format (Members J) α) (h : Object J) : (parameter f h).toOption = f.read h.val :=
  toOption_require ..

theorem OtherInfo_eq (h : Object J) (id : Ascii) (n) : ((do
      OtherInfo id (← parameter (Rfc7515Second.optional "apu" encoded) h) (← parameter (Rfc7515Second.optional "apv" encoded) h) n
    : Result _).toOption.map bitsOfBytesMsb) = Rfc7518.ECDH_ES.OtherInfo h.val (ascii.write id) n := by
  simp only [toOption_bind, parameter_eq, optional_eq, encoded_eq, Rfc7518.ECDH_ES.OtherInfo,
    Rfc7518.ECDH_ES.apu, Rfc7518.ECDH_ES.apv, OtherInfo, ← counted_eq, ASCII_eq, toOption_ensure, toOption_pure, funext id_eq]
  rcases Rfc7515.Object.optional h.val "apu" _ with _ | u; · rfl
  rcases Rfc7515.Object.optional h.val "apv" _ with _ | v; · rfl
  have : (∀ a ∈ u, ∀ b ∈ v, a ≠ b) ↔ (u.isSome → u ≠ v) := by cases u <;> cases v <;> simp
  simp only [some_then, guard_then, this]
  split <;> try rfl
  cases counted (ASCII id) <;> cases counted (u.elim [] fun x => x) <;> cases counted (v.elim [] fun x => x) <;> split <;> simp [*, bits_digits, binary, BitVec.ofNatLT_eq_ofNat]

/-- An agreement of the first text applies the key derivation to `Z`. -/
def Yields (agreement : Rfc7518.ECDH_ES.Agreement) (h : Object J) (Z : Result Bytes) : Prop :=
  ∀ L (KDF : Sp80056a.KeyDerivation L), Rfc7518.ECDH_ES.epk h.val >>= (agreement · KDF) = Z.toOption >>= KDF

theorem epk_eq (h : Object J) (c) {P} : Rfc7518.ECDH_ES.epk h.val >>= (crv c).readPoint = some P ↔
    ∃ Q, (epk ≫ Key.members).read h.val = some (.EC ⟨c, Q, none⟩) ∧ P = point c Q := by
  simp only [epk, comp, required_eq, record_eq, Rfc7518.ECDH_ES.epk, then_eq_some, guard_eq_some, mem_names,
    Option.not_isSome_iff_eq_none, Option.pure_def, Option.some.injEq, exists_const]
  constructor
  · rintro ⟨_, ⟨m, hm, d, rfl⟩, hP⟩
    have := hP
    simp only [Rfc7518.Crv.readPoint, then_eq_some, guard_eq_some] at this
    obtain ⟨_, ht, _, hc, _, ⟨rfl, rfl⟩, -⟩ := this
    obtain ⟨c', hc', e⟩ := Option.map_eq_some_iff.1 ((crv_read m).symm.trans hc)
    cases crv_inj.1 e
    obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 ((point_read c m ht hc).trans hP)
    exact ⟨Q, ⟨m, hm, by simp [Key.members, EC.members, show kty.read m = _ from ht, hc', hQ, Rfc7515Second.optional, d]⟩, rfl⟩
  · rintro ⟨Q, ⟨m, hm, e⟩, rfl⟩
    simp only [Key.members, then_eq_some] at e
    obtain ⟨t, ht, e⟩ := e
    split at e <;> simp only [EC.members, Option.map_eq_map, Option.map_eq_some_iff, then_eq_some, reduceCtorEq, and_false,
      exists_false, Option.pure_def, Option.some.injEq, Key.EC.injEq, exists_eq_right] at e
    obtain ⟨_, hc, _, hQ, _, hd, ⟨⟩⟩ := e
    refine ⟨_, ⟨m, hm, ?_, rfl⟩, by rw [← point_read c m ht (by rw [crv_read, hc]; rfl), hQ]; rfl⟩
    simpa using optional_read.1 hd

omit [Given] in
theorem CDH_eq (c : Crv) (d) (Q : c.Point) : (·.toList) <$> Sp80056a.ECC.CDH c.domain d Q.val =
    (·.toList) <$> Sp80056a.ECC.CDH (crv c).D (scalar c d) (point c Q) := by cases c <;> rfl

theorem ECDH_producer (coins : Coins) (c Q d) (h : Object J) :
    Yields (Rfc7518.ECDH_ES.producer (crv c) (point c Q) (scalars coins _ 0)) h (ECDH (.EC ⟨c, Q, d⟩) h (.producer coins)) := by
  intro L KDF
  have e : scalars coins (crv c) 0 = scalar c (coins.scalars c 0) := by cases c <;> rfl
  have mul (P : c.Point) : (crv c).D.mul (scalar c (coins.scalars c 0)) (crv c).D.G = some (point c P) ↔
    c.domain.mul (coins.scalars c 0) c.domain.G = P.val := by cases c <;> rfl
  ext K
  simp only [Rfc7518.ECDH_ES.producer, ← bind_assoc (x := Rfc7518.ECDH_ES.epk _), then_eq_some (x := _ >>= _),
    Sp80056a.onePassDH.U, e, ECDH, toOption_bind, parameter_eq]
  constructor
  · rintro ⟨_, hP, hK⟩
    obtain ⟨P, hx, rfl⟩ := (epk_eq h c).1 hP
    simp only [then_eq_some, guard_eq_some, mul] at hK
    obtain ⟨_, g, Z, hZ, hK⟩ := hK
    have := CDH_eq c (coins.scalars c 0) Q
    exact ⟨Z, by rw [hx]; simpa [g, Key.point, hZ, Option.bind_eq_some_iff] using this, hK⟩
  · rintro ⟨Z, hZ, hK⟩
    obtain ⟨x, hx, hZ⟩ := then_eq_some.1 hZ
    split at hZ <;> simp only [toOption_bind, toOption_ensure, then_eq_some, guard_eq_some, Key.point, toOption_dite,
      toOption_throw, toOption_pure, Option.dite_none_right_eq_some, reduceCtorEq, Option.some.injEq, toOption_require] at hZ
    obtain ⟨_, g, _, ⟨rfl, rfl⟩, _, rfl, hZ⟩ := hZ
    obtain ⟨Z', a, rfl⟩ := Option.map_eq_some_iff.1 ((CDH_eq c _ Q).symm.trans (Option.map_eq_some_iff.2 (by simpa using hZ)))
    exact ⟨_, (epk_eq h c).2 ⟨_, hx, rfl⟩, by simp [mul, g, a, hK]⟩

/-- The full validation in the first text succeeds for every point of these curves. -/
theorem ECDH_recipient (c Q d) (h : Object J) :
    Yields (Rfc7518.ECDH_ES.recipient (crv c) (scalar c d)) h (ECDH (.EC ⟨c, Q, some d⟩) h .recipient) := by
  intro L KDF
  have valid (P : c.Point) : Sp80056a.ECC.fullValidation (crv c).D (Point.val (some (point c P))) = some (point c P) := by
    have on : (crv c).D.OnCurve (some (point c P)) := by cases c <;> exact P.2
    have := (Sp80056a.ECC.partialValidation_eq_some_iff (crv c).D).2 ⟨rfl, on⟩
    obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (show (Sp80056a.ECC.fullValidation (crv c).D _).isSome by
      rw [Sp80056a.ECC.fullValidation_isSome, Sp800186.fullValidation_eq_partial _ (by cases c <;> rfl),
        ← Sp80056a.ECC.partialValidation_isSome, this]; rfl)
    rw [e, ← this, ((Sp80056a.ECC.fullValidation_eq_some_iff _).1 e).1]
  ext K
  simp only [Rfc7518.ECDH_ES.recipient, ← bind_assoc (x := Rfc7518.ECDH_ES.epk _), then_eq_some (x := _ >>= _),
    Sp80056a.onePassDH.V, ECDH, toOption_bind, parameter_eq, some_then, Sp80056a.ECC.Method.validate]
  constructor
  · rintro ⟨_, hP, hK⟩
    obtain ⟨P, hx, rfl⟩ := (epk_eq h c).1 hP
    simp only [valid, some_then, then_eq_some] at hK
    obtain ⟨Z, hZ, hK⟩ := hK
    have := CDH_eq c d P
    exact ⟨Z, by rw [hx]; simpa [Key.scalar, hZ, Option.bind_eq_some_iff] using this, hK⟩
  · rintro ⟨Z, hZ, hK⟩
    obtain ⟨x, hx, hZ⟩ := then_eq_some.1 hZ
    split at hZ <;> simp only [toOption_bind, then_eq_some, Key.scalar, toOption_dite,
      toOption_throw, toOption_pure, Option.dite_none_right_eq_some, reduceCtorEq, Option.some.injEq, toOption_require] at hZ
    obtain ⟨_, ⟨rfl, ⟨⟩⟩, _, rfl, hZ⟩ := hZ
    obtain ⟨Z', a, rfl⟩ := Option.map_eq_some_iff.1 ((CDH_eq c d _).symm.trans (Option.map_eq_some_iff.2 (by simpa using hZ)))
    exact ⟨_, (epk_eq h c).2 ⟨_, hx, rfl⟩, by simp [valid, a, hK]⟩

/-! ## 4.6 -/

theorem agreed_eq {agreement h Z} (y : Yields agreement h Z) (name n) : (agreed Z h name n).toOption = (do
    let id ← (Rfc7515Second.algorithm h name).toOption
    (·.toList) <$> Rfc7518.ECDH_ES.agreedKey agreement h.val (ascii.write id) n) := by
  simp only [agreed, toOption_bind, Rfc7518.ECDH_ES.agreedKey]
  refine congrArg _ (funext fun id => ?_)
  have info := OtherInfo_eq h id (8 * n)
  have swap {α β γ : Type} (x : Option α) (y : Option β) (f : α → β → Option γ) :
      (x >>= fun a => y >>= f a) = y >>= fun b => x >>= (f · b) := by cases x <;> cases y <;> rfl
  simp only [toOption_bind] at info
  conv => rhs; rw [swap (Rfc7518.ECDH_ES.epk _), map_bind, ← info]
  cases parameter (Rfc7515Second.optional "apu" encoded) h; · rfl
  cases parameter (Rfc7515Second.optional "apv" encoded) h; · rfl
  simp only [toOption_ok, some_then]
  cases OtherInfo ..; · rfl
  simp only [toOption_ok, some_then, Option.map_some, ← map_bind, y _ _, concatKDF_eq]
  cases Z <;> simp [Option.map_eq_bind, Option.bind_assoc]

theorem ECDH_ES_eq {agreement h Z} (y : Yields agreement h Z) (role) {alg} (names : Names h (ascii.write alg)) (n w)
    {cipher} (c : ∀ s, cipher (aes s) = wrap s role) : effect n (pure (ECDH_ES Z h n role w)) =
      effect₁ (Rfc7518.ECDH_ES.mode agreement cipher h.val (ascii.write alg) n (w.map aes)) := by
  obtain ⟨ha, enc, he⟩ := names
  cases w with
  | none =>
    have : Rfc7516.enc h.val = some (ascii.write enc) := by
      obtain ⟨_, a, b⟩ := then_eq_some.1 ((algorithm_eq h "enc").symm.trans (eq_ok.1 he))
      exact (ascii_bijective ..).1 b ▸ a
    simp [effect, effect₁, ECDH_ES, Rfc7518.ECDH_ES.mode, KeyManagement.effect, agreed_eq y, he, this, sized_eq,
      Option.map_eq_bind, Option.bind_assoc]
  | some s =>
    have : (Rfc7515Second.algorithm h).toOption = some alg := by
      rw [algorithm_eq, show Rfc7515.Object.required .. = _ from ha]; exact (ascii_bijective ..).2 rfl
    have size : s.octets = 4 * (aes s).Nk := by cases s <;> rfl
    simp [effect, effect₁, ECDH_ES, Rfc7518.ECDH_ES.mode, KeyManagement.effect, agreed_eq y, this, size,
      Option.map_eq_bind, Option.bind_assoc, funext (KW_eq s role _), c]

/-! ## 4.7 -/

theorem iv_eq (name n) (h : Object J) : (parameter (required name (encoded ≫ .length n)) h).toOption =
    Rfc7515.Object.required h.val name Rfc7515.Json.octets? >>= Rfc7515.sized n := by
  simp [parameter, required, comp, encoded_eq, Rfc7515.Object.required, sized_eq, Option.bind_assoc]

/-- The first text does not relate the header to the generator. This is the check that it records the value drawn. -/
def drawn (role : Role) (h : Members J) (name : String) : Option Unit :=
  Rfc7515.Object.required h name Rfc7515.Json.octets? >>= fun X => (role.drawn X).toOption

def gcm (s : Size) : Role → (aes s).Key → Members J → Option Rfc7518.Cipher
  | .producer _ => Rfc7518.AES_GCM_KW.encrypt (aes s)
  | .recipient => Rfc7518.AES_GCM_KW.decrypt (aes s)

theorem GCMKW_eq (s k h role) : (GCMKW s (.oct k) h role).toOption.map (fun f X => (f X).toOption) = (do
    drawn role h.val "iv"
    gcm s role (← Rfc7515.sized _ k) h.val) := by
  have size : Rfc7515.sized (4 * (aes s).Nk) k = ((length s.octets).read k).map (·.cast (by cases s <;> rfl)) := by
    cases s <;> exact Option.map_id'.symm
  simp only [GCMKW, Key.secret, toOption_bind, toOption_pure, some_then, iv_eq, drawn, size, sized, toOption_require]
  cases (length s.octets).read k <;> cases role <;>
    simp only [gcm, Rfc7518.AES_GCM_KW.encrypt, Rfc7518.AES_GCM_KW.decrypt, Rfc7518.iv, Rfc7518.tag] <;>
    rcases Rfc7515.Object.required h.val "iv" _ with _ | iv <;> try simp
  all_goals
    rcases e : Rfc7515.sized 12 iv with _ | IV; · simp
    obtain rfl := (length_bijective 12 iv IV).1 e
    generalize Option.bind _ (Rfc7515.sized 16) = tag
    cases tag <;> simp [length, GCM_encrypt, GCM_decrypt, Option.bind_assoc, Option.map_eq_bind,
      Vector.toList_inj]

/-! ## 4.8 -/

theorem PBES2_eq (s alg k h role) : (PBES2 s alg (.oct k) h role).toOption.map (fun f X => (f X).toOption) = (do
    drawn role h.val "p2s"
    wrap s role <$> Rfc7518.PBES2.derive s.sha (aes s) k h.val alg) := by
  have count : p2c.read h.val = Rfc7518.PBES2.count h.val := by
    refine congrArg (Option.bind _) (funext fun v => ?_)
    cases v <;> try rfl
    exact dite_congr (propext Int.lt_toNat.symm) (fun _ => rfl) fun _ => rfl
  simp only [PBES2, Key.secret, toOption_bind, toOption_pure, some_then, parameter_eq, drawn, toOption_require, count,
    Rfc7518.PBES2.derive, Rfc7518.PBES2.salt, p2s, required, comp, encoded_eq, Rfc7515.Object.required, ← bind_assoc
      (x := List.lookup _ _)]
  rcases h.val.lookup "p2s" >>= Rfc7515.Json.octets? with _ | S; · rfl
  by_cases l : 8 ≤ S.length <;> cases Rfc7518.PBES2.count h.val <;> simp [only, l, Option.map_bind]
  refine congrArg _ (funext fun _ => ?_)
  cases s <;> simp [Option.map_eq_bind, ← funext (KW_eq _ role _), salt] <;> rfl

/-! ## 4.1 -/

def management : Management → Rfc7518.JWE.Algorithm
  | .RSA1_5 => .RSA1_5
  | .RSA_OAEP => .RSA_OAEP Fips180.SHA1.bytes
  | .RSA_OAEP_256 => .RSA_OAEP Fips180.SHA256.bytes
  | .KW s => .AES_KW (aes s)
  | .dir => .dir
  | .ECDH_ES w => .ECDH_ES (w.map aes)
  | .GCMKW s => .AES_GCM_KW (aes s)
  | .PBES2 s => .PBES2 s.sha (aes s)

omit [Given] in
theorem managements_eq (s) : Rfc7518.JWE.algorithms.lookup s = (Management.named.read s).map management := by
  have names : ([.RSA1_5, .RSA_OAEP, .RSA_OAEP_256] ++ Size.all.map Management.KW ++ [Management.dir, .ECDH_ES none] ++
      [Management.ECDH_ES ∘ some, .GCMKW, .PBES2].flatMap Size.all.map : List Management).map Management.named.write =
    Rfc7518.JWE.algorithms.map (·.1) := by decide +kernel
  simp only [Size.all, Rfc7518.JWE.algorithms, List.flatMap_cons, List.flatMap_nil, List.map, List.cons_append,
    List.nil_append, List.cons.injEq, Function.comp] at names
  refine lookup_eq Management.named_bijective (fun a => ?_) (by decide +kernel) s
  rcases a with _ | _ | _ | s | _ | (_ | s) | s | s <;> (try cases s) <;> simp only [names] <;> rfl

/-- Key management of the first text with the checks that it leaves out. -/
def checked (role : Role) (K₁ : Rfc7516.KeyManagement) : Rfc7516.KeyManagement := fun h alg n => do
  match Rfc7518.JWE.algorithms.lookup alg with
  | some (.AES_GCM_KW _) => drawn role h "iv"
  | some (.PBES2 ..) => drawn role h "p2s"
  | _ => pure ()
  K₁ h alg n

/-- It is enough to compare what the modes do for each algorithm of the table. -/
theorem same_of_effect {K : Keying J} {K₁ : Rfc7516.KeyManagement} {M : Object J → ℕ → Management → Result KeyManagement}
    (hK : ∀ alg h n, K alg h n = supported Management.named alg >>= M h n)
    (unknown : ∀ h alg n, Rfc7518.JWE.algorithms.lookup alg = none → K₁ h alg n = none)
    (known : ∀ h alg a n, Names h (ascii.write alg) → ascii.write alg = Management.named.write a →
      effect n (M h n a) = K₁ h.val (ascii.write alg) n >>= effect₁) : SameSend K K₁ ∧ SameReceive K K₁ := by
  have (h : Object J) alg (names : Names h alg) n : (ascii.read alg = none ∧ K₁ h.val alg n = none) ∨
      ∃ a, ascii.read alg = some a ∧ effect n (K a h n) = K₁ h.val alg n >>= effect₁ := by
    rcases e : ascii.read alg with _ | a
    · exact .inl ⟨rfl, unknown _ _ _ (by rw [managements_eq, ascii_names.2.1 e]; rfl)⟩
    obtain rfl := (ascii_bijective ..).1 e
    refine .inr ⟨a, rfl, ?_⟩
    rw [hK, supported]
    rcases e' : Management.named.read (ascii.write a) with _ | b
    · rw [unknown _ _ _ (by rw [managements_eq, e']; rfl)]; rfl
    · exact known h a b n names ((Management.named_bijective ..).1 e')
  constructor <;> intro h alg names n <;> rcases this h alg names n with ⟨a, b⟩ | ⟨a, b, c⟩ <;> intros
  · rw [a, b]; rfl
  · rw [b]; exact send_congr c _
  · rw [a, b]; rfl
  · rw [b]; exact receive_congr c ..

omit [Given] in
theorem effect_cipher {n} {r : Result Cipher} {r₁} (e : r.toOption.map (fun f X => (f X).toOption) = r₁) :
    effect n (.keyEncryption <$> r) = (.keyEncryption <$> r₁ >>= effect₁) ∧
    effect n (.keyWrapping <$> r) = (.keyWrapping <$> r₁ >>= effect₁) := by
  subst e; cases r <;> exact ⟨rfl, rfl⟩

/-- The algorithms with a symmetric key, for both roles. -/
theorem symmetric_effect (role k) (h : Object J) (n s) :
    effect n ((Management.KW s).mode role (.oct k) h n) =
      (do return .keyWrapping (wrap s role (← Rfc7515.sized _ k))) >>= effect₁ ∧
    effect n (Management.dir.mode role (.oct k) h n) = (do return .directEncryption (← Rfc7515.sized n k)) >>= effect₁ ∧
    effect n ((Management.GCMKW s).mode role (.oct k) h n) = (do
      drawn role h.val "iv"
      .keyWrapping <$> gcm s role (← Rfc7515.sized _ k) h.val) >>= effect₁ ∧
    effect n ((Management.PBES2 s).mode role (.oct k) h n) = (do
      drawn role h.val "p2s"
      .keyWrapping <$> wrap s role <$> Rfc7518.PBES2.derive s.sha (aes s) k h.val (Management.named.write (.PBES2 s))) >>=
        effect₁ := by
  refine ⟨?_, ?_, (effect_cipher (GCMKW_eq ..)).2.trans ?_, (effect_cipher (PBES2_eq ..)).2.trans ?_⟩
  · simp only [← funext (KW_eq s role _)]
    cases s <;> simp [effect, effect₁, Management.mode, Key.secret, sized, sized_eq, KeyManagement.effect,
      Option.map_eq_bind, Option.bind_assoc] <;> rfl
  · simp [effect, effect₁, Management.mode, Key.secret, KeyManagement.effect, Option.map_eq_bind, Option.bind_assoc]
  all_goals simp only [map_bind]

theorem refused {role : Role} {key : Key} {h : Object J} (e : (ECDH key h role).toOption = none) (n w) :
    effect n ((Management.ECDH_ES w).mode role key h n) = none := by
  cases w <;> simp [effect, Management.mode, ECDH_ES, KeyManagement.effect, agreed, e]

theorem producer_effect (coins : Coins) (key : Key) (h alg a n) (names : Names h (ascii.write alg))
    (e : ascii.write alg = Management.named.write a) : effect n (a.mode (.producer coins) key h n) =
      checked (.producer coins) (Rfc7518.encryptKey («public» key) coins.nonzero coins.octets (scalars coins · 0))
        h.val (ascii.write alg) n >>= effect₁ := by
  have found : Rfc7518.JWE.algorithms.lookup (ascii.write alg) = some (management a) := by
    rw [managements_eq, (Management.named_bijective ..).2 e]; rfl
  have other {K : Key} (hK : ∀ c, (K.point c).toOption = none) : (ECDH K h (.producer coins)).toOption = none := by
    simp only [ECDH, toOption_bind]; refine Option.bind_eq_none_iff.2 fun _ _ => ?_; split <;> simp [hK]
  simp only [checked, Rfc7518.encryptKey, found, some_then]
  rcases key with ⟨c, Q, d⟩ | K | k
  · rcases a with _ | _ | _ | s | _ | w | s | s <;> simp only [management, «public»]
    case ECDH_ES =>
      rw [Management.mode, ECDH_ES_eq (ECDH_producer coins c Q d h) _ names n w (cipher := Rfc7518.AES_KW.wrap) fun _ => rfl]
      rfl
    all_goals simp [effect, Management.mode, RSA1_5, OAEP, GCMKW, PBES2, Key.rsaPublic, Key.secret]
  · rcases a with _ | _ | _ | s | _ | w | s | s <;> simp only [management, «public»]
    case ECDH_ES => rw [refused (other fun _ => rfl)]; simp
    case RSA1_5 =>
      refine (effect_cipher ?_).1
      simp only [RSA1_5, Rfc7518.RSA1_5.encrypt, toOption_bind, rsaPublic_eq, guard_then]
      split <;> try rfl
      refine congrArg some (funext fun X => ?_)
      have (PS : RBG _) (hPS : ∀ x ∈ PS, 0x00 ∉ x) : (discard (require .noRandomness PS) >>= fun _ => require .tooLong
          (Rfc8017.RSAES_PKCS1_V1_5_ENCRYPT K.P X PS hPS >>= (pure ·.toList))).toOption =
          Vector.toList <$> Rfc8017.RSAES_PKCS1_V1_5_ENCRYPT K.P X PS hPS := by
        cases PS
        · simp [Rfc8017.RSAES_PKCS1_V1_5_ENCRYPT]
        · exact (toOption_require ..).trans (map_eq_pure_bind ..).symm
      exact this ..
    case RSA_OAEP | RSA_OAEP_256 =>
      refine (effect_cipher ?_).1
      simp only [OAEP, Rfc7518.RSA_OAEP.encrypt, toOption_bind, rsaPublic_eq, guard_then]
      split <;> try rfl
      refine congrArg some (funext fun X => ?_)
      cases coins.octets _ <;> simp [Rfc8017.RSAES_OAEP_ENCRYPT, Option.map_eq_bind]
    all_goals simp [effect, Management.mode, GCMKW, PBES2, Key.secret]
  · rcases a with _ | _ | _ | s | _ | w | s | s <;> simp only [management, «public»]
    case ECDH_ES => rw [refused (other fun _ => rfl)]; simp
    case KW => exact (symmetric_effect _ k h n s).1
    case dir => exact (symmetric_effect _ k h n .first).2.1
    case GCMKW => exact (symmetric_effect _ k h n s).2.2.1
    case PBES2 => exact e ▸ (symmetric_effect _ k h n s).2.2.2
    all_goals rfl

theorem recipient_effect (key : Key) {key₁} (hk : «private» key = some key₁) (h alg a n)
    (names : Names h (ascii.write alg)) (e : ascii.write alg = Management.named.write a) :
    effect n (a.mode .recipient key h n) =
      checked .recipient (Rfc7518.decryptKey key₁) h.val (ascii.write alg) n >>= effect₁ := by
  have found : Rfc7518.JWE.algorithms.lookup (ascii.write alg) = some (management a) := by
    rw [managements_eq, (Management.named_bijective ..).2 e]; rfl
  have other {K : Key} (hK : ∀ c, (K.scalar c).toOption = none) : (ECDH K h .recipient).toOption = none := by
    simp only [ECDH, toOption_bind]; refine Option.bind_eq_none_iff.2 fun _ _ => ?_; split <;> simp [hK]
  simp only [checked, Rfc7518.decryptKey, found, some_then]
  rcases key with ⟨c, Q, _ | d⟩ | ⟨P, _ | ⟨d, S⟩⟩ | k <;> cases hk
  · rcases a with _ | _ | _ | s | _ | w | s | s <;> simp only [management]
    case ECDH_ES =>
      rw [Management.mode, ECDH_ES_eq (ECDH_recipient c Q d h) _ names n w (cipher := Rfc7518.AES_KW.unwrap) fun _ => rfl]
      rfl
    all_goals simp [effect, Management.mode, RSA1_5, OAEP, GCMKW, PBES2, Key.rsaPrivate, Key.secret]
  · have rsa (f : Rfc8017.PrivateKey → Bytes → Option Bytes) := rsaPrivate_eq P d S fun K => some (f K)
    rcases a with _ | _ | _ | s | _ | w | s | s <;> simp only [management]
    case ECDH_ES => rw [refused (other fun _ => rfl)]; simp
    case RSA1_5 =>
      refine (effect_cipher (.trans ?_ (rsa _))).1
      simp [RSA1_5, Option.map_eq_bind, Option.bind_assoc]
    case RSA_OAEP | RSA_OAEP_256 =>
      refine (effect_cipher (.trans ?_ (rsa fun K => (Rfc8017.RSAES_OAEP_DECRYPT _ (Rfc8017.MGF1 _) K · [])))).1
      simp [OAEP, Option.map_eq_bind, Option.bind_assoc]
    all_goals simp [effect, Management.mode, GCMKW, PBES2, Key.secret]
  · rcases a with _ | _ | _ | s | _ | w | s | s <;> simp only [management]
    case ECDH_ES => rw [refused (other fun _ => rfl)]; simp
    case KW => exact (symmetric_effect _ k h n s).1
    case dir => exact (symmetric_effect _ k h n .first).2.1
    case GCMKW => exact (symmetric_effect _ k h n s).2.2.1
    case PBES2 => exact e ▸ (symmetric_effect _ k h n s).2.2.2
    all_goals rfl

theorem producer_eq (coins : Coins) (key : Key) : SameSend (keying (.producer coins) fun _ => pure key)
    (checked (.producer coins) (Rfc7518.encryptKey («public» key) coins.nonzero coins.octets (scalars coins · 0))) :=
  (same_of_effect (fun _ _ _ => rfl) (fun _ _ _ e => by simp [checked, Rfc7518.encryptKey, e]) (producer_effect coins key)).1

omit [Given] in
/-- A recipient draws nothing. -/
theorem checked_recipient (key) : checked .recipient (Rfc7518.decryptKey key) = Rfc7518.decryptKey key := by
  funext h alg n
  simp only [checked, Rfc7518.decryptKey, drawn, Role.drawn]
  rcases Rfc7518.JWE.algorithms.lookup alg with _ | a; · rfl
  cases a <;> cases key <;> try rfl
  all_goals simp only [Rfc7518.AES_GCM_KW.decrypt, Rfc7518.iv, Rfc7518.PBES2.decrypt, Rfc7518.PBES2.derive, Rfc7518.PBES2.salt]
  all_goals cases Rfc7515.Object.required .. <;> simp

theorem recipient_eq (key : Key) {key₁} (hk : «private» key = some key₁) :
    SameReceive (keying .recipient fun _ => pure key) (Rfc7518.decryptKey key₁) :=
  checked_recipient key₁ ▸ (same_of_effect (fun _ _ _ => rfl) (fun _ _ _ e => by simp [checked, Rfc7518.decryptKey, e])
    (recipient_effect key hk)).2

/-- The whole of decryption, with the tables of this document. -/
theorem decryptCompact_tables (key : Key) {key₁} (hk : «private» key = some key₁) (deflate) (s : (n : ℕ) → ℕ → RBG n) (r) :
    (decryptCompact (algorithms deflate) support (keying .recipient fun _ => pure key) (s · 0) r).toOption.map
      (·, [true]) =
      Rfc7516.decrypt Given.I ⟨(Rfc7518.encryptions.lookup ·), ⟨deflate.write, deflate.read⟩, fun _ => none⟩
        (Rfc7518.decryptKey key₁) s .compact r :=
  decryptCompact_eq (algorithms_eq deflate) (recipient_eq key hk) r

/-! ## A -/

omit [Given] in
theorem oids_eq : (∀ a ∈ Signature.all, Rfc7518.JWS.identifiers.lookup (Signature.named.write a) = a.oid) ∧
    (∀ a ∈ Management.all, Rfc7518.JWE.identifiers.lookup (Management.named.write a) = a.oid) ∧
    ∀ a ∈ Encryption.all, Rfc7518.encryptions.identifiers.lookup (Encryption.named.write a) = a.oid := by
  decide +kernel

end Standards.Rfc7518Second.Agree
