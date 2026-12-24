import Standards.Rfc5480
import Standards.Rfc7518
import Standards.Sp80038d.Lemmas
import Theorems.Fips186.Ecdsa
import Theorems.Fips186.Keys
import Theorems.Rfc7516
import Theorems.Rfc8017
import Theorems.Sec1.Symmetric
import Theorems.Sp800186.Curves

/-! Keys are read as they were written, signatures validate, and both parties determine the same CEK and plaintext. -/
namespace Standards.Rfc7518
open Rfc4648 Rfc7515 Rfc7516 Rfc8017
open Sec1 (Interval integerToOctets octetsToInteger mlen)

/-! ## 2 Base64urlUInt -/

theorem minimum_isLeast (x : ℕ) : IsLeast {n | 0 < n ∧ x < 2 ^ (8 * n)} (minimum x) := by
  refine ⟨⟨by simp [minimum], lt_minimum x⟩, fun n ⟨hn, h⟩ => ?_⟩
  have : x.log2 < 8 * n := if h0 : x = 0 then by simp [h0, hn] else (Nat.log2_lt h0).2 h
  unfold minimum; omega

@[simp] theorem Base64urlUInt.decode_eq_some {s x} : decode s = some x ↔ Base64urlUInt x = s := by
  simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some, BASE64URL.decode_eq_some, exists_const,
    Option.pure_def, Option.some.injEq, Base64urlUInt]
  refine ⟨?_, fun e => ⟨_, e, by simp [Sec1.octetsToInteger_integerToOctets], Sec1.octetsToInteger_integerToOctets ..⟩⟩
  rintro ⟨X, rfl, l, rfl⟩
  congr 1
  exact congrArg Vector.toList (Sec1.octetsToInteger_injective (M' := ⟨X.toArray, l⟩) (Sec1.octetsToInteger_integerToOctets ..))

theorem example_uint : Base64urlUInt 0 = "AA" ∧ Base64urlUInt 65537 = "AQAB" := by decide +kernel

/-! ## 6 Keys -/

instance (crv : Crv) : crv.K.Valid := by cases crv <;> exact inferInstanceAs (Fq.prime _).Valid
instance (crv : Crv) : crv.D.Valid := by cases crv <;> unfold Crv.D <;> infer_instance

/-- 3.4, 6.2.1.2 and 6.2.2.1: one length serves for coordinates, private keys and the halves of a signature. -/
theorem Crv.lengths (crv : Crv) : mlen crv.K = crv.octets ∧ crv.privateLength = crv.octets ∧ crv.D.n < 2 ^ (8 * crv.octets) := by
  cases crv <;> decide +kernel

private theorem dec (X) : BASE64URL.decode (BASE64URL X) = some X := BASE64URL.decode_eq_some.2 rfl
private theorem size {n} (X : Vector Byte n) : sized n X.toList = some X := sized_eq_some.2 rfl

private theorem readUInt_writeUInt (x) : readUInt (writeUInt x) = some x := by
  simp [readUInt, writeUInt, Json.string?, Base64urlUInt.decode_eq_some.2 rfl, x.2]

private theorem Crv.readPoint_writePoint {crv : Crv} {Q} (h : crv.D.OnCurve (some Q)) (more : Object) :
    ofJWK (crv.writePoint Q ++ more) = some crv ∧ crv.readPoint (crv.writePoint Q ++ more) = some Q := by
  have : ofJWK (crv.writePoint Q ++ more) = some crv := by
    cases crv <;> simp [ofJWK, writePoint, Object.required, List.lookup, Json.string?, name]
  simp only [readPoint, this]
  simp [kty, writePoint, Object.required, List.lookup, Json.string?, readCoordinate, writeCoordinate, Json.octets?, dec,
    size, Sec1.octetsToElement_elementToOctets, guard, h]

/-- The parts of the key belong together. -/
def Private.Valid : Private → Prop
  | EC crv Q d => crv.D.mul d crv.D.G = some Q
  | RSA P d others => KeyPair P (.first P.n d) ∧ ∀ K ∈ others, KeyPair P (.second K)
  | oct _ => True

def Public.Valid : Public → Prop
  | EC crv Q => crv.D.OnCurve (some Q)
  | RSA P => 3 ≤ P.e.val ∧ P.e.val ≤ P.n - 1
  | oct _ => True

private theorem point {crv : Crv} {d : ℕ} {Q} (h : crv.D.mul d crv.D.G = some Q) : (d • crv.D.base).1 = some Q :=
  (Curve.Point.val_nsmul ..).trans h

theorem Private.Valid.public {key : Private} (h : key.Valid) : key.public.Valid := by
  cases key <;> simp only [Private.public, Public.Valid]
  exacts [point h ▸ (_ • Domain.base _).2, have ⟨_, v, _⟩ := h.1; ⟨v.2.1, v.2.2.1⟩]

/-- 6.3.2: the other parameters are optimizations. -/
theorem RSA.optimization {P d K} (h : (Private.RSA P d (some K)).Valid) : RSADP (.second K) = RSADP (.first P.n d) :=
  RSADP_congr (h.2 K rfl) h.1

theorem Private.Valid.witness : (∀ crv, ∃ Q d, (EC crv Q d).Valid) ∧
    ∃ P d K, (RSA P d (some K)).Valid ∧ (RSA P d none).Valid ∧ RSA.large P.n := by
  refine ⟨fun crv => ⟨crv.D.G, ⟨1, by cases crv <;> decide +kernel⟩, ?_⟩, ?_⟩
  · cases crv <;> (unfold Valid; decide +kernel)
  · obtain ⟨n, d, p, q, h⟩ := Fips186.KeyPair.witness
    have l := h.len_eq
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp [Fips186.len] at l)
    have hd : 0 < d := Nat.zero_lt_of_lt (Fips186.keyPair_iff.1 h).2.2.2.2.1
    have k := Fips186.KeyPair.rfc8017 (n := ⟨n, hn⟩) (e := ⟨65537, by decide⟩) (d := ⟨d, hd⟩) h
    obtain ⟨K, e, v, -⟩ := k.choose_spec.1.exists_key
    exact ⟨_, _, K.secondForm, ⟨k, fun _ c => Option.some.inj c ▸ e ▸ v.keyPair.2⟩, ⟨k, nofun⟩,
      by simpa [RSA.large, modBits, Fips186.len, hn.ne'] using l.ge⟩

private theorem Public.ofJWK_append {key : Public} (h : key.Valid) {more : Object} (c : more.lookup "crv" = none) :
    ofJWK (key.toJWK ++ more) = some key := by
  cases key
  · simp [ofJWK, toJWK, Crv.readPoint_writePoint h]
  all_goals simp [ofJWK, toJWK, Crv.ofJWK, RSA.writePublic, RSA.readPublic, oct.write, oct.read, kty, Object.required,
    List.lookup, c, Json.string?, Json.octets?, guard, readUInt_writeUInt, dec]
  simp only [Valid] at h; simp [h]

theorem Public.ofJWK_toJWK {key : Public} (h : key.Valid) : ofJWK key.toJWK = some key := by
  simpa using ofJWK_append h (more := []) rfl

theorem Private.ofJWK_toJWK {key : Private} (h : key.public.Valid) : ofJWK key.toJWK = some key := by
  unfold ofJWK
  rcases key with ⟨crv, Q, d⟩ | ⟨P, d, others⟩ | k
  · rw [toJWK, show crv.writePoint Q = (Public.EC crv Q).toJWK from rfl, Public.ofJWK_append (key := .EC crv Q) h (by rfl)]
    simp [Public.toJWK, Crv.writePoint, Object.required, List.lookup, Crv.readPrivate, Crv.writePrivate, Json.octets?,
      Json.string?, dec, size, Sec1.octetsToInteger_integerToOctets, d.2]
  · have t := fun l => mapM_map (f := RSA.readTriplet) (g := RSA.writeTriplet) (l := l) fun T _ => by
      simp [RSA.readTriplet, RSA.writeTriplet, Json.object?, Object.names, Object.required, List.lookup, readUInt_writeUInt]
    rw [toJWK, List.append_assoc, show RSA.writePublic P = (Public.RSA P).toJWK from rfl, Public.ofJWK_append (key := .RSA P) h]
    all_goals rcases others with _ | ⟨_, _, _, _, _, _ | _⟩ <;>
      simp [Public.toJWK, RSA.writePublic, RSA.writeOthers, RSA.readOthers, member, Object.required, Object.withDefault,
        Object.names, List.lookup, readUInt_writeUInt, guard, Json.array?, t, RSA.readTriplet, RSA.writeTriplet, Json.object?]
  · rw [toJWK, show oct.write k = (Public.oct k).toJWK from rfl, Public.ofJWK_toJWK (key := .oct k) h]; rfl

/-! ## 3 Digital signatures and MACs -/

/-- 3.2: the comparison of the encoded values has the same result for every received string. -/
theorem HMAC.validateEncoded_eq (H key M s) :
    validateEncoded H key M s = (BASE64URL.decode s).any (validate H key M) := by
  unfold validateEncoded validate; rw [Bool.eq_iff_iff]; cases sign H key M <;> simp [Option.any_eq_true]

/-- 3.4: R and S fit, and the signature validates. -/
theorem ECDSA.validate_sign {crv H d k M Q r} (h : crv.D.mul d crv.D.G = some Q) (e : sign crv H d k M = some r)
    (short : 8 * M.length < 2 ^ H.B) : ∃ σ, r = some σ ∧ validate crv H Q M σ := by
  have l : (bitsOfBytesMsb M).length < 2 ^ H.B := by simpa
  simp only [sign, l, dite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨σ, e, e'⟩ := e
  obtain ⟨R, S, rfl, v⟩ := Fips186.ECDSA.verify_sign _ _ e
  have := crv.lengths.2.2; have := R.2; have := S.2
  simp only [Option.pure_def] at e'
  rw [dif_yes ⟨by omega, by omega⟩] at e'
  refine ⟨_, (Option.some.inj e').symm, ?_⟩
  simp [validate, short, Sec1.rightmost, List.take_of_length_le, Sec1.octetsToInteger_integerToOctets, ← h, v]

theorem validate_sign {key : Private} (h : key.Valid) {salt k alg M σ} {accept : Bool} (e : sign key salt k alg M = some (some σ))
    (a : alg = "none" → accept) : validate key.public accept alg M σ := by
  unfold sign at e; unfold validate
  rcases ha : JWS.algorithms.lookup alg with _ | _ | _ | _ | _ | _ <;> cases key <;>
    simp only [ha, Private.public, Option.pure_def, Option.some.injEq, reduceCtorEq, Option.map_eq_map] at e ⊢
  · obtain ⟨_, e', rfl⟩ := Option.map_eq_some_iff.1 e
    simp [HMAC.validate, e']
  · simp only [RSASSA_PKCS1_v1_5.sign, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some, exists_const,
      Option.pure_def, KeyPair.n_eq h.1] at e
    simpa [RSASSA_PKCS1_v1_5.validate, RSASSA_PKCS1_V1_5_VERIFY_iff h.1] using e
  · split at e <;> simp only [Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at e
    obtain ⟨_, e, τ, rfl, rfl⟩ := e
    obtain ⟨_, e', v⟩ := ECDSA.validate_sign h e (by
      by_contra n; simp [ECDSA.sign, n] at e)
    simp_all
  · simp only [RSASSA_PSS.sign, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some, exists_const,
      Option.pure_def, KeyPair.n_eq h.1, Option.some.injEq] at e
    simp only [RSASSA_PSS.validate, RSASSA_PSS_VERIFY_iff h.1, e.1, true_and, decide_eq_true_eq]
    exact ⟨_, Option.map_eq_some_iff.2 e.2⟩
  all_goals
    obtain ⟨_, _, hl, -⟩ := List.lookup_eq_some_iff.1 ha
    have : (alg, JWS.Algorithm.unsecured) ∈ JWS.algorithms := by simp [hl]
    clear hl ha
    simp_all [JWS.algorithms, Unsecured.validate, Unsecured.sign]

/-- The hypothesis of `Rfc7515.validate_create`. -/
theorem accepted {key : Private} (h : key.Valid) {I : Implementation} {accept : Bool} {p o} (salt k)
    (u : ∀ members, I.members p = some members →
      I.Understands (members ++ o) ∧ (alg (members ++ o) = some "none" → accept)) :
    Operation.Accepted ⟨p, o, sign key salt k⟩ I fun _ => validate key.public accept := by
  intro m header hm hj
  obtain rfl : m ++ o = header := by simp_all [JOSE_Header, Json.object?]
  exact ⟨(u m hm).1, fun _ ha _ _ e => validate_sign h e fun c => (u m hm).2 (c ▸ ha)⟩

/-- 3.6: an Unsecured JWS needs the consent of the application and the empty signature. -/
theorem validate_none (key accept M σ) : validate key accept "none" M σ ↔ accept ∧ σ = [] := by
  have : JWS.algorithms.lookup "none" = some .unsecured := rfl
  simp [validate, this, Unsecured.validate]

/-- RFC 7516, section 9: no value is in both tables. -/
theorem disjoint : ∀ a ∈ JWS.algorithms.map (·.1), a ∉ JWE.algorithms.map (·.1) := by decide +kernel

/-! ## 5 Content encryption -/

theorem AES_GCM.decrypt_eq_some {a key IV A C T P} : (decrypt a key IV A C T).map (·.toList) = some P ↔
    (encrypt a key IV A P).map (fun r => (r.1.toList, r.2.toList)) = some (C, T) := by
  have := Sp80038d.GCM_AD_eq_some (Rfc3394.AES (Nr := a.Nr) key) Rfc5116.lengthsGCM 128 (bitsOfBytesMsb IV)
    (bitsOfBytesMsb C) (bitsOfBytesMsb A) (bitsOfBytesMsb T) (bitsOfBytesMsb P)
  have bits {n} {X : Vector Bool (8 * n)} {Y} : (bytesOfBitsMsb X).toList = Y ↔ X.toList = bitsOfBytesMsb Y :=
    ⟨fun e => by rw [← e, bitsOfBytesMsb_bytesOfBitsMsb], fun e => bitsOfBytesMsb_inj (by rw [bitsOfBytesMsb_bytesOfBitsMsb, e])⟩
  simp only [decrypt, encrypt, Option.bind_eq_bind, Option.pure_def, Option.map_eq_some_iff, Option.bind_eq_some_iff,
    Option.dite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at this ⊢
  constructor
  · rintro ⟨_, ⟨X, e, rfl⟩, e'⟩
    obtain ⟨h, e⟩ := this.1 ⟨X, e, bits.1 e'⟩
    exact ⟨_, ⟨by simp [Rfc5116.lengthsGCM] at h; omega, rfl⟩, bits.2 e.1, bits.2 e.2⟩
  · rintro ⟨_, ⟨h, rfl⟩, e⟩
    obtain ⟨X, e, e'⟩ := this.2 ⟨_, bits.1 e.1, bits.1 e.2⟩
    exact ⟨_, ⟨X, e, rfl⟩, bits.2 e'⟩

theorem AES_GCM.encrypt_isSome {a key IV A P} : (encrypt a key IV A P).isSome ↔
    Sp80038d.PermittedP (8 * P.length) ∧ Sp80038d.PermittedA (8 * A.length) := by
  simp [encrypt, Sp80038d.PermittedP, Sp80038d.PermittedA]; omega

theorem AES_GCM.PermittedIVs_iff {IVs} : PermittedIVs IVs ↔ IVs.length ≤ 2 ^ 32 ∧ IVs.Nodup := by
  simp [PermittedIVs, Sp80038d.PermittedInvocations]

namespace AES_CBC_HMAC_SHA2
variable {X : AES_CBC_HMAC_SHA2}

theorem keys_append (K : X.Key) : (X.keys K).1 ++ (X.keys K).2 = K := by
  simp [keys, ← Vector.toList_inj, Sec1.rightmost, List.take_of_length_le]

theorem M_isSome {K A IV E} : (X.M K A IV E).isSome ↔
    8 * A.length < 2 ^ 64 ∧ X.H.B + (A.length + 16 + E.length + 8) < X.H.max := by
  simp [M]

/-- 5.2.2.1: the input of the MAC determines A, IV and E. -/
theorem input_inj {A A' E E' : Bytes} {IV IV' : Vector Byte 16} {h h'}
    (e : A ++ IV ++ E ++ AL A h = A' ++ IV' ++ E' ++ AL A' h') : A = A' ∧ IV = IV' ∧ E = E' := by
  obtain ⟨e, l⟩ := List.append_inj' e (by simp)
  have := congrArg octetsToInteger l
  simp only [AL, Sec1.octetsToInteger_integerToOctets] at this
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨rfl, e'⟩ := List.append_inj e (by omega)
  simpa [Vector.toList_inj] using List.append_inj e' (by simp)

/-- 5.2.2.2: decryption accepts exactly the outputs of encryption if T_LEN is MAC_KEY_LEN, and none of them otherwise. -/
theorem decrypt_eq_some (inv : ∀ IV, (X.CBC_PKCS7 IV).Inverse) (l : X.T_LEN = X.MAC_KEY_LEN) {K IV A E T P} :
    X.decrypt K IV A E T = some P ↔ (X.encrypt K IV A P).map (fun r => (r.1, r.2.toList)) = some (E, T) := by
  simp only [decrypt, encrypt, Option.bind_eq_bind, Option.pure_def, Option.map_eq_some_iff, Option.bind_eq_some_iff,
    guard_eq_some, exists_const, inv IV _ P E, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨M, e, rfl, rfl⟩; exact ⟨_, ⟨M, e, rfl⟩, rfl, by simp [l]⟩
  · rintro ⟨_, ⟨M, e, rfl⟩, rfl, rfl⟩; exact ⟨M, e, by simp [l], rfl⟩

theorem decrypt_eq_none (l : X.T_LEN ≠ X.MAC_KEY_LEN) (K IV A E) (T : Vector Byte X.T_LEN) :
    X.decrypt K IV A E T = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  simp only [decrypt, Ne, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some]
  rintro _ ⟨_, -, _, e, -⟩
  exact l (by simpa only [Vector.length_toList] using congrArg List.length e)

end AES_CBC_HMAC_SHA2

/-- 5.2.3 to 5.2.5 and 5.3: the lengths of key and IV, and half of the HMAC output is the tag. -/
theorem lengths : encryptions.map (fun e => (e.2.keyLength, e.2.ivLength)) =
      [(32, 16), (48, 16), (64, 16), (16, 12), (24, 12), (32, 12)] ∧
    ∀ X ∈ [AES_128_CBC_HMAC_SHA_256, AES_192_CBC_HMAC_SHA_384, AES_256_CBC_HMAC_SHA_512],
      X.T_LEN = X.MAC_KEY_LEN ∧ X.H.L = 2 * X.T_LEN := by
  simp only [List.forall_mem_cons]; decide

/-- 7.1.2: the columns of requirements have the names of their tables, and the words of 7.1.1. -/
theorem requirements_names : JWS.requirements.map (·.1) = JWS.algorithms.map (·.1) ∧
    JWE.requirements.map (·.1) = JWE.algorithms.map (·.1) ∧ encryptions.requirements.map (·.1) = encryptions.map (·.1) ∧
    ∀ r ∈ JWS.requirements ++ JWE.requirements ++ encryptions.requirements ++ kty.requirements ++ Crv.requirements,
      PermittedName r.1 ∧ PermittedLevel false r.2 := by
  unfold PermittedName PermittedLevel; decide +kernel

theorem encryptions_correct : ∀ e ∈ encryptions, e.2.Correct := by
  have cbc {X : AES_CBC_HMAC_SHA2} (inv) (l) : X.contentEncryption.Correct := fun _ _ _ _ _ _ e =>
    (AES_CBC_HMAC_SHA2.decrypt_eq_some inv l).2 e
  have gcm (a) : (AES_GCM.contentEncryption a).Correct := fun _ _ _ _ _ _ e => AES_GCM.decrypt_eq_some.2 e
  simp only [encryptions, List.forall_mem_cons, gcm, true_and]
  exact ⟨cbc (Rfc8018.AES_CBC_Pad_inverse · |>.1) rfl, cbc (Rfc8018.AES_CBC_Pad_inverse · |>.2.1) rfl,
    cbc (Rfc8018.AES_CBC_Pad_inverse · |>.2.2) rfl, nofun⟩

/-! ## 4 Key management -/

theorem AES_KW.unwrap_eq_some {a KEK CEK X} : unwrap a KEK X = some CEK ↔ wrap a KEK CEK = some X :=
  (Sec1.AES_KW_correct a.Nk KEK CEK X).symm

namespace ECDH_ES

/-- 4.6.2: OtherInfo determines the four parameters. -/
theorem OtherInfo_inj {h h' id id' L L' info} (e : OtherInfo h id L = some info) (e' : OtherInfo h' id' L' = some info)
    (ascii : IsASCII id ∧ IsASCII id') : id = id' ∧ (apu h).map (·.getD []) = (apu h').map (·.getD []) ∧
      (apv h).map (·.getD []) = (apv h').map (·.getD []) ∧ L = L' := by
  have key {D D' x x' r r'} (e : counted D = some x) (e' : counted D' = some x') (a : x ++ r = x' ++ r') : D = D' ∧ r = r' := by
    simp only [counted, Option.dite_none_right_eq_some, Option.some.injEq, Sp80056a.Counted.bits] at e e'
    obtain ⟨_, rfl⟩ := e; obtain ⟨_, rfl⟩ := e'
    rw [List.append_assoc, List.append_assoc] at a
    obtain ⟨l, a⟩ := List.append_inj a (by simp)
    have : D.length = D'.length := by simpa using congrArg BitVec.toNat (bitsMsb_inj (Vector.toList_inj.1 l))
    exact (List.append_inj a (by simp [this])).imp_left bitsOfBytesMsb_inj
  simp only [OtherInfo, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, List.append_assoc,
    List.append_nil] at e e'
  obtain ⟨u, hu, v, hv, -, -, _, a, _, b, _, c, e⟩ := e
  obtain ⟨u', hu', v', hv', -, -, _, a', _, b', _, c', e'⟩ := e'
  split at e <;> split at e' <;> simp only [Option.bind_some, Option.bind_none, Option.some.injEq, reduceCtorEq] at e e'
  subst e; have e := e'
  obtain ⟨e₁, e⟩ := key a a' e.symm
  obtain ⟨e₂, e⟩ := key b b' e
  obtain ⟨e₃, e⟩ := key c c' e
  have same (x : Option Bytes) : x.elim [] (·) = x.getD [] := by cases x <;> rfl
  simp only [same] at e₂ e₃
  exact ⟨ASCII_inj ascii.1 ascii.2 e₁, by simp [*], by simp [*], by simpa using congrArg BitVec.toNat (bitsMsb_inj (Vector.toList_inj.1 e))⟩

theorem ConcatKDF_isSome {L info Z} : (ConcatKDF L info Z).isSome ↔
    0 < L ∧ L ≤ (2 ^ 32 - 1) * 256 ∧ 32 + 8 * Z.length + info.length < 2 ^ 64 := by
  rw [Option.isSome_iff_exists]
  simp [ConcatKDF, Sp80056a.oneStep, Sp80056c.OneStep.KDM, Sp80056c.Option1, Sp80056c.SHA_256, ceilDiv]
  by_cases h : 32 + 8 * Z.length + info.length > 18446744073709551615
  · erw [dif_yes h]; simp; omega
  · erw [dif_no h]; simp; omega

/-- 4.6: the cofactor is 1, so the primitive of SP 800-56A gives the compact output of RFC 6090, 4.2. -/
theorem CDH_eq (crv : Crv) (d Q) : Sp80056a.ECC.CDH crv.D d Q =
    (crv.D.mul d (some Q)).map fun P => Sp80056a.fieldElementToByteString P.1 := by
  rw [Sp80056a.ECC.CDH, show crv.D.h = 1 by cases crv <;> rfl, one_mul]; cases crv.D.mul d (some Q) <;> rfl

/-- The recipient derives what the producer derives. -/
def Agree (recipient producer : Agreement) : Prop :=
  ∀ epk L (KDF : Sp80056a.KeyDerivation L) key, producer epk KDF = some key → recipient epk KDF = some key

theorem agree {crv : Crv} {d : Interval crv.D.n} {Q} (h : crv.D.mul d crv.D.G = some Q) (ephemeral) :
    Agree (recipient crv d) (producer crv Q ephemeral) := by
  intro epk L KDF key e
  simp only [producer, recipient, Sp80056a.onePassDH.U, Sp80056a.onePassDH.V, Sp80056a.ECC.CDH, Sp80056a.ECC.Method.validate,
    Sp80056a.ECC.fullValidation, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some, exists_const] at e ⊢
  obtain ⟨Qe, r, m, Z, hZ, e⟩ := e
  have a := point m; have b := point h
  have c : crv.D.mul (crv.D.h * d) Qe = crv.D.mul (crv.D.h * ephemeral) Q := by
    rw [← a, ← b, ← Curve.Point.val_nsmul, ← Curve.Point.val_nsmul, smul_smul, smul_smul]; congr 2; ring
  have n : crv.D.mul crv.D.n Qe = none := by
    rw [← a, ← Curve.Point.val_nsmul, Curve.Point.val_eq_none, smul_smul, Domain.nsmul_base_eq_zero_iff]; simp
  have o : crv.D.OnCurve (some Qe) := a ▸ (_ • Domain.base _).2
  exact ⟨Qe, r, _, rfl, Qe, by simp [Point.val, Fq.ofNat?_val, n, o], Z, c ▸ hZ, e⟩

theorem decryptKey_mode {recipient producer} (h : Agree recipient producer) {header alg n wrapping random CEK X}
    (e : Rfc7516.encryptKey random (mode producer AES_KW.wrap header alg n wrapping) = some (CEK, X)) (substitute) :
    Rfc7516.decryptKey substitute X (mode recipient AES_KW.unwrap header alg n wrapping) = some CEK := by
  have key {id n k} (e : agreedKey producer header id n = some k) : agreedKey recipient header id n = some k := by
    simp only [agreedKey, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_map, Option.map_eq_some_iff] at *
    obtain ⟨a, b, c, d, k, e, f⟩ := e
    exact ⟨a, b, c, d, k, h _ _ _ _ e, f⟩
  cases wrapping <;> simp only [mode, Rfc7516.encryptKey, Rfc7516.decryptKey, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, guard_eq_some] at e ⊢
  · obtain ⟨_, ⟨a, b, c⟩, rfl, rfl⟩ := e
    exact ⟨_, ⟨a, b, key c⟩, (), rfl, rfl⟩
  · obtain ⟨_, -, k, a, _, b, rfl, rfl⟩ := e
    exact ⟨k, key a, by simp [AES_KW.unwrap_eq_some.2 b, size]⟩

end ECDH_ES

/-- 4.8.1.1: the salt value determines the algorithm and the Salt Input. -/
theorem PBES2.salt_inj {h h' a a' S} (e : salt h a = some S) (e' : salt h' a' = some S) (z : 0 ∉ UTF8 a ∧ 0 ∉ UTF8 a') :
    a = a' ∧ h.required "p2s" Json.octets? = h'.required "p2s" Json.octets? := by
  simp only [salt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e e'
  obtain ⟨x, hx, -, -, rfl⟩ := e; obtain ⟨y, hy, -, -, e⟩ := e'
  have := congrArg (List.splitOn 0 · |>.head?) e
  simp only [List.append_assoc, List.singleton_append, List.splitOn_append_cons_self_of_not_mem, z, not_false_eq_true,
    List.head?_cons, Option.some.injEq] at this
  exact ⟨Option.some.inj ((UTF8.decode_eq_some.2 rfl).symm.trans (UTF8.decode_eq_some.2 this)), by simp_all⟩

/-- 4.8: this is PBES2 of RFC 8018, 6.2.2, with key unwrap as the decryption operation. -/
theorem PBES2.decrypt_eq {H a P header Alg X S c} (hS : salt header Alg = some S) (hc : count header = some c)
    (f : a.Key → Bytes → Bytes) :
    decrypt H a P header Alg >>= (· X) = Rfc8018.PBES2_Decryption (Rfc8018.PBKDF2 (Rfc8018.HMAC.PRF H))
      ⟨⟨4 * a.Nk, by cases a <;> decide⟩, f, AES_KW.unwrap a⟩ P X S c := by
  simp [decrypt, derive, hS, hc, Rfc8018.PBES2_Decryption, Option.bind_map]

private theorem cipher {n} {random : RBG n} {CEK X} {f g : Bytes → Option Bytes}
    (inv : ∀ X, f CEK.toList = some X → g X = some CEK.toList) :
    (Rfc7516.encryptKey random (.keyEncryption f) = some (CEK, X) →
      ∀ s, Rfc7516.decryptKey s X (.keyEncryption g) = some CEK) ∧
    (Rfc7516.encryptKey random (.keyWrapping f) = some (CEK, X) →
      ∀ s, Rfc7516.decryptKey s X (.keyWrapping g) = some CEK) := by
  constructor <;> intro e s <;> simp only [Rfc7516.encryptKey, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e <;> obtain ⟨_, -, _, e, rfl, rfl⟩ := e <;>
    simp [Rfc7516.decryptKey, inv _ e, size]

theorem recovers {key : Private} (h : key.Valid) (PS seed ephemeral header) :
    Recovers (decryptKey key) (encryptKey key.public PS seed ephemeral) header := by
  intro a n m random CEK X hm e
  simp only [encryptKey, decryptKey, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm ⊢
  obtain ⟨alg, ha, hm⟩ := hm
  simp only [ha, Option.some.injEq, exists_eq_left']
  cases alg <;> cases key <;> simp only [Private.public, reduceCtorEq, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hm ⊢
  case dir.oct => obtain ⟨k, hk, rfl⟩ := hm; cases e; exact ⟨_, ⟨_, hk, rfl⟩, fun _ => rfl⟩
  case ECDH_ES.EC => subst hm; exact ⟨_, rfl, ECDH_ES.decryptKey_mode (ECDH_ES.agree h _) e⟩
  case AES_KW.oct =>
    obtain ⟨k, hk, rfl⟩ := hm
    exact ⟨_, ⟨_, hk, rfl⟩, (cipher fun _ => AES_KW.unwrap_eq_some.2).2 e⟩
  all_goals simp only [RSA1_5.encrypt, RSA1_5.decrypt, RSA_OAEP.encrypt, RSA_OAEP.decrypt, AES_GCM_KW.encrypt,
    AES_GCM_KW.decrypt, PBES2.encrypt, PBES2.decrypt, Option.map_eq_map, Option.map_eq_some_iff, Option.bind_eq_bind,
    Option.bind_eq_some_iff, guard_eq_some, exists_const, Option.pure_def, Option.some.injEq] at hm ⊢
  · obtain ⟨_, ⟨l, rfl⟩, rfl⟩ := hm
    exact ⟨_, ⟨_, ⟨l, rfl⟩, rfl⟩,
      (cipher fun X e => (RSAES_PKCS1_V1_5_DECRYPT_eq_some h.1).2 ⟨_, _, e⟩).1 e⟩
  · obtain ⟨_, ⟨l, rfl⟩, rfl⟩ := hm
    exact ⟨_, ⟨_, ⟨l, rfl⟩, rfl⟩, (cipher fun X e => (RSAES_OAEP_DECRYPT_eq_some h.1).2 ⟨_, e⟩).1 e⟩
  · obtain ⟨k, hk, _, ⟨IV, hIV, T, hT, rfl⟩, rfl⟩ := hm
    refine ⟨_, ⟨k, hk, _, ⟨IV, hIV, T, hT, rfl⟩, rfl⟩, (cipher fun X e => ?_).2 e⟩
    simp only [Option.bind_eq_some_iff, guard_eq_some, exists_const, Option.some.injEq] at e
    obtain ⟨⟨C, _⟩, e', rfl, rfl⟩ := e
    exact AES_GCM.decrypt_eq_some.2 (by simp [e'])
  · obtain ⟨_, ⟨k, hk, rfl⟩, rfl⟩ := hm
    exact ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, (cipher fun _ => AES_KW.unwrap_eq_some.2).2 e⟩

/-! ## A Identifiers -/

/-- A.1 to A.3: the names are in the tables, and the identifiers are those of RFCs 3394, 5480, 8017 and 8018. -/
theorem identifiers_eq :
    (JWS.identifiers.map (·.1) ++ ["none"] = JWS.algorithms.map (·.1) ∧
      JWE.identifiers.map (·.1) ⊆ JWE.algorithms.map (·.1) ∧
      encryptions.identifiers.map (·.1) = encryptions.map (·.1)) ∧
    JWS.identifiers.map (·.2) = [Rfc8018.id_hmacWithSHA256, Rfc8018.id_hmacWithSHA384, Rfc8018.id_hmacWithSHA512,
      sha256WithRSAEncryption, sha384WithRSAEncryption, sha512WithRSAEncryption, Rfc5480.ecdsa_with_SHA256,
      Rfc5480.ecdsa_with_SHA384, Rfc5480.ecdsa_with_SHA512, id_RSASSA_PSS, id_RSASSA_PSS, id_RSASSA_PSS] ∧
    JWE.identifiers.map (·.2) = [rsaEncryption, id_RSAES_OAEP, id_RSAES_OAEP, Rfc5480.id_ecDH, Rfc3394.id_aes128_wrap,
      Rfc3394.id_aes192_wrap, Rfc3394.id_aes256_wrap] ∧
    [Rfc8018.aes128_CBC_PAD, Rfc8018.aes192_CBC_PAD, Rfc8018.aes256_CBC_PAD] <+: encryptions.identifiers.map (·.2) := by
  decide +kernel

/-! ## Examples -/

/-- RFC 7515, A.1. -/
theorem example_HS256 : HMAC.validateEncoded Fips180.SHA256.bytes (bytesBE (n := 64)
    0x0323354b2b0fa5bc837e0665777ba68f5ab328e6f054c928a90f84b2d2502ebfd3fb5a92d20647ef968ab4c377623d223d2e2172052e4f08c0cd9af567d080a3)
    (ASCII ("eyJ0eXAiOiJKV1QiLA0KICJhbGciOiJIUzI1NiJ9." ++
      "eyJpc3MiOiJqb2UiLA0KICJleHAiOjEzMDA4MTkzODAsDQogImh0dHA6Ly9leGFtcGxlLmNvbS9pc19yb290Ijp0cnVlfQ"))
    "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk" := by
  rw [Fips180.Fast.SHA256.bytes_eq]; decide +kernel

/-- C. -/
theorem example_OtherInfo : ECDH_ES.OtherInfo [("apu", .string "QWxpY2U"), ("apv", .string "Qm9i")] "A128GCM" 128 =
    some (bitsOfBytesMsb [0, 0, 0, 7, 65, 49, 50, 56, 71, 67, 77, 0, 0, 0, 5, 65, 108, 105, 99, 101, 0, 0, 0, 3, 66, 111, 98,
      0, 0, 0, 128]) := by
  decide +kernel

/-- A reader for one JSON text. -/
def reader : Implementation :=
  ⟨fun t => if t = "{\"alg\":\"none\"}" then some (.object [("alg", .string "none")]) else none, fun _ _ => false, true⟩

/-- The header of RFC 7515, A.5, and the payload of A.4. -/
theorem example_unsecured :
    (create reader (UTF8 "Payload") [⟨some "{\"alg\":\"none\"}", [], sign none (fun _ => none) fun crv _ =>
      ⟨1, by cases crv <;> decide +kernel⟩⟩]).map (· >>= JWS.compact) =
      some (some "eyJhbGciOiJub25lIn0.UGF5bG9hZA.") ∧
    ∀ accept, Rfc7515.validate reader (fun _ => validate none accept) .compact "eyJhbGciOiJub25lIn0.UGF5bG9hZA." =
      if accept then some (UTF8 "Payload", [true]) else none := by
  decide +kernel

/-- The hypotheses of `Rfc7516.decrypt_encrypt` are met by Direct Encryption with A128GCM. -/
theorem example_direct : ∃ (I : Implementation) (A : Algorithms) (h : String), A.Correct ∧
    ∀ (key : Vector Byte 16) (IV : (n : ℕ) → Vector Byte n) (P : Bytes) PS seed ephemeral substitute,
      P.length < 2 ^ 32 → ∃ jwe,
      Rfc7516.encrypt I A h [] [([], encryptKey (.oct key) PS seed ephemeral)] [] P (fun _ => none) (IV ·) = some jwe ∧
      jwe.decrypt I A (decryptKey (.oct key)) substitute = some (P, [true]) := by
  let header : Object := [("alg", .string "dir"), ("enc", .string "A128GCM")]
  let A : Algorithms := ⟨(encryptions.lookup ·), ⟨id, some⟩, fun _ => none⟩
  have correct : A.Correct := ⟨fun name E e => by
    obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e
    exact encryptions_correct (name, E) (by rw [e]; simp), fun _ => rfl, nofun⟩
  refine ⟨⟨fun _ => some (.object header), fun _ _ => false, true⟩, A, "{\"alg\":\"dir\",\"enc\":\"A128GCM\"}", correct,
    fun key IV P PS seed ephemeral substitute l => ?_⟩
  obtain ⟨⟨C, T⟩, e⟩ := Option.isSome_iff_exists.1 ((AES_GCM.encrypt_isSome (a := .A128) (key := key) (IV := IV 12)
    (A := AAD (some "{\"alg\":\"dir\",\"enc\":\"A128GCM\"}") none) (P := P)).2
      ⟨by simp [Sp80038d.PermittedP]; omega, by unfold Sp80038d.PermittedA; decide +kernel⟩)
  refine Exists.imp (fun jwe e => ⟨e, (decrypt_encrypt e correct (fun _ => true) (by simp) ?_).1⟩) ?_
  · rintro _ (_ | ⟨_, _ | _⟩) m j hm hj
    cases hm; cases hj
    exact ⟨nofun, recovers (key := .oct key) trivial PS seed ephemeral _⟩
  · have b : JWE.algorithms.lookup "dir" = some .dir := rfl
    have c : alg header = some "dir" ∧ enc header = some "A128GCM" := by decide +kernel
    have d : JOSE_Header header [] = some header ∧ crit.produce Rfc7516.registered header [] = some () ∧
      zip A header [] = some none := ⟨rfl, rfl, rfl⟩
    have f : (Json.object header).nonEmptyObject? = some header := rfl
    generalize "{\"alg\":\"dir\",\"enc\":\"A128GCM\"}" = h at e ⊢
    suffices ∀ E, A.enc "A128GCM" = some E → E.ivLength > 0 → ∀ (key : Vector Byte E.keyLength) x,
        E.encrypt key (IV _) (AAD (some h) none) P = some x → ∃ jwe, Rfc7516.encrypt
          ⟨fun _ => some (.object header), fun _ _ => false, true⟩ A h []
          [([], encryptKey (.oct key) PS seed ephemeral)] [] P (fun _ => none) (IV ·) = some jwe from
      this (AES_GCM.contentEncryption .A128) rfl (by decide) key _ (congrArg (Option.map _) e)
    intro E a _ key x e
    simp [Rfc7516.encrypt, Implementation.members, shared, encryptKey, Rfc7516.encryptKey, size, *]

end Standards.Rfc7518
